/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Position
public import CoarseMoveCountTradeableVolatilitySynthesis.Refine

/-!
# Attempts between two scales

With scales `1` and `p` a price path splits into attempts. Each attempt leaves a multiple of `p` in
one direction and ends at the next visit to a multiple of `p`. The combined position is a single
function of the current references, and its cash flow is a potential difference plus a linear function
of the two counts on every arc.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {n p j : ℕ} {g : ℝ}

/-- The two scales in units of the finer one. -/
def duo (p : ℕ) : Fin 2 → ℕ := ![1,p]

/-- One step of an attempt that left `i p` in direction `δ`: outward, inward, or completing it. -/
def Step (p : ℕ) (i δ v w r : ℤ) : Prop :=
  (∃ l : ℕ, l+1 < p ∧ v = i*p + δ*l ∧ w = i*p + δ*(l+1) ∧ r = i*p) ∨
  (∃ l : ℕ, l+1 < p ∧ v = i*p + δ*(l+1) ∧ w = i*p + δ*l ∧ r = i*p) ∨
  (v = i*p + δ*(p-1) ∧ w = (i+δ)*p ∧ r = (i+δ)*p)

theorem not_multiple {i δ k : ℤ} (hk : 0 < k ∧ k < p) (hδ : δ = 1 ∨ δ = -1) :
    ¬ (p : ℤ) ∣ i*p + δ*k := by
  intro hd
  have := (dvd_add_right (dvd_mul_left (p : ℤ) i)).mp hd
  have : (p : ℤ) ∣ k := by
    rcases hδ with rfl | rfl
    · simpa using this
    · simpa using this
  have := Int.le_of_dvd hk.1 this
  omega

theorem step_int {v w i : ℤ} (hn : |v - i*p| < p) (hm : w = v+1 ∨ w = v-1) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ Step p i δ v w (if (p : ℤ) ∣ w then w else i*p) := by
  have out (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (l : ℕ) (hl : l < p) (hv : v = i*p + δ*l)
      (hw : w = i*p + δ*(l+1)) : Step p i δ v w (if (p : ℤ) ∣ w then w else i*p) := by
    by_cases h : l+1 < p
    · refine .inl ⟨l,h,hv,hw,ite_eq_right ?_⟩
      rw [hw]
      exact not_multiple ⟨by omega,by omega⟩ hδ
    · have : (l : ℤ) + 1 = p := by omega
      have hw : w = (i+δ)*p := by rw [hw,this]; ring
      refine .inr (.inr ⟨by rw [hv,← this]; ring,hw,?_⟩)
      rw [ite_eq_left (by rw [hw]; exact dvd_mul_left _ _),hw]
  have back (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (l : ℕ) (hl : l+1 < p) (hv : v = i*p + δ*(l+1))
      (hw : w = i*p + δ*l) : Step p i δ v w (if (p : ℤ) ∣ w then w else i*p) := by
    refine .inr (.inl ⟨l,hl,hv,hw,?_⟩)
    rcases Nat.eq_zero_or_pos l with rfl | h
    · have : w = i*p := by rw [hw]; simp
      rw [ite_eq_left (by rw [this]; exact dvd_mul_left _ _),this]
    · rw [ite_eq_right (by rw [hw]; exact not_multiple ⟨by omega,by omega⟩ hδ)]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  rcases hm with hm | hm
  · by_cases h : 0 ≤ v - i*p
    · obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le h
      exact ⟨1,.inl rfl,out 1 (.inl rfl) l (by omega) (by linarith) (by linarith)⟩
    · obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i*p - v - 1 by omega)
      exact ⟨-1,.inr rfl,back (-1) (.inr rfl) l (by omega) (by linarith) (by linarith)⟩
  · by_cases h : 0 ≤ i*p - v
    · obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le h
      exact ⟨-1,.inr rfl,out (-1) (.inr rfl) l (by omega) (by linarith) (by linarith)⟩
    · obtain ⟨l,hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v - i*p - 1 by omega)
      exact ⟨1,.inl rfl,back 1 (.inl rfl) l (by omega) (by linarith) (by linarith)⟩

theorem step_cases (hp : 2 ≤ p) {e : Node 1 × Node 1}
    (h : IsMove (n*p) (duo p) e.1.1 e.2.1) (hv : Valid (duo p) e.1.1)
    (hi : 0 < e.1.1 1 ∧ e.1.1 1 < (n*p : ℕ)) :
    ∃ i δ : ℤ, (δ = 1 ∨ δ = -1) ∧ 0 < i ∧ i < n ∧ e.1.1 1 = i*p ∧
      Step p i δ (e.1.1 0) (e.2.1 0) (e.2.1 1) := by
  obtain ⟨hm,hr⟩ := move_price (q := duo p) rfl h
  have hr := hr 1
  have hp' : (0 : ℤ) < p := by omega
  obtain ⟨⟨i,hi'⟩,hn⟩ := hv 1
  change e.1.1 1 = p * i at hi'
  change |e.1.1 0 - e.1.1 1| < (p : ℤ) at hn
  change e.2.1 1 = if (p : ℤ) ∣ e.2.1 0 then e.2.1 0 else e.1.1 1 at hr
  rw [mul_comm] at hi'
  rw [hi'] at hn hr hi
  have hi₀ : 0 < i := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hp'.le
    omega
  have hin : i < n := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_right hn hp'.le
    push_cast at hi
    omega
  obtain ⟨δ,hδ,h⟩ := step_int hn hm
  exact ⟨i,δ,hδ,hi₀,hin,hi',hr ▸ h⟩

/-- Distance over which the combined position is adjusted: `j` steps toward settlement, one elsewhere. -/
def reach (n p j : ℕ) (v : Fin 2 → ℤ) : ℕ :=
  if (v 1 = p ∧ v 0 < v 1) ∨ (v 1 = n*p - p ∧ v 1 < v 0) then j else 1

/-- The adjusted part of the current distance to the reference. -/
def used (n p j : ℕ) (v : Fin 2 → ℤ) : ℝ := min (reach n p j v) |((v 0 - v 1 : ℤ) : ℝ)|

/-- The combined position, multiplied by `2 j + n - 2`. -/
def tilt (n p j : ℕ) (v : Fin 2 → ℤ) : ℝ :=
  2 * v 1 / p - n + 2 * (v 0 - v 1).sign * used n p j v

/-- The potential of the combined position. -/
def level (n p j : ℕ) (g : ℝ) (v : Fin 2 → ℤ) : ℝ :=
  -((v 1)^2 / p) - (2*j*(p-1-g) - j^2 + j - 2*(p-1-g)) - 2 * v 1 * (v 0 - v 1).sign * used n p j v -
    (used n p j v)^2 + (|((v 0 - v 1 : ℤ) : ℝ)| - used n p j v) * (1+2*g)

section Values
variable {i δ : ℤ} {v : Fin 2 → ℤ} {l : ℕ}

/-- The number of adjusted steps in the attempt from `i p` in direction `δ`. -/
def span (n j : ℕ) (i δ : ℤ) : ℕ := if (i = 1 ∧ δ = -1) ∨ (i = n-1 ∧ δ = 1) then j else 1

theorem used_eq (hp : 0 < p) (hδ : δ = 1 ∨ δ = -1) (h₀ : v 0 = i*p + δ*l) (h₁ : v 1 = i*p) :
    used n p j v = min (span n j i δ : ℝ) l ∧ (v 0 - v 1).sign * used n p j v = δ * min (span n j i δ : ℝ) l ∧
      |((v 0 - v 1 : ℤ) : ℝ)| = l := by
  have hp' : (p : ℤ) ≠ 0 := by omega
  have hd : v 0 - v 1 = δ*l := by rw [h₀,h₁]; ring
  have ha : |((v 0 - v 1 : ℤ) : ℝ)| = l := by
    rw [hd]
    rcases hδ with rfl | rfl <;> simp
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h₂ (a : ℕ) : min (a : ℝ) ((0 : ℕ) : ℝ) = 0 := by simp
    rw [used,ha,h₂,h₂,mul_zero,mul_zero]
    exact ⟨rfl,rfl,rfl⟩
  have hr : reach n p j v = span n j i δ := by
    unfold reach span
    congr 1
    rw [h₀,h₁]
    have e₁ : i*p = p ↔ i = 1 := by
      rw [mul_eq_right₀ hp']
    have e₂ : i*p = n*p-p ↔ i = n-1 := by
      rw [show (n : ℤ)*p-p = (n-1)*p by ring,mul_left_inj' hp']
    rw [e₁,e₂]
    rcases hδ with rfl | rfl <;> simp <;> omega
  have hs : (v 0 - v 1).sign = δ := by
    rw [hd]
    rcases hδ with rfl | rfl
    · rw [one_mul]; exact Int.sign_eq_one_of_pos (by omega)
    · rw [Int.sign_eq_neg_one_of_neg (by omega)]
  exact ⟨by rw [used,ha,hr],by rw [used,ha,hr,hs],ha⟩

theorem tilt_eq (hp : 0 < p) (hδ : δ = 1 ∨ δ = -1) (h₀ : v 0 = i*p + δ*l) (h₁ : v 1 = i*p) :
    tilt n p j v = 2*i - n + 2*δ*min (span n j i δ : ℝ) l := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [tilt,mul_assoc,(used_eq hp hδ h₀ h₁).2.1,h₁]
  push_cast
  field_simp

theorem level_eq (hp : 0 < p) (hδ : δ = 1 ∨ δ = -1) (h₀ : v 0 = i*p + δ*l) (h₁ : v 1 = i*p) :
    level n p j g v = -(p*i^2) - (2*j*(p-1-g) - j^2 + j - 2*(p-1-g)) -
      2*(i*p)*δ*min (span n j i δ : ℝ) l - (min (span n j i δ : ℝ) l)^2 +
        (l - min (span n j i δ : ℝ) l)*(1+2*g) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨h₂,h₃,h₄⟩ := used_eq (n := n) (j := j) hp hδ h₀ h₁
  rw [level,mul_assoc (2 * (v 1 : ℝ)),h₃,h₂,h₄,h₁]
  push_cast
  field_simp

end Values

/-- The case analysis of Section 7 for one step of an attempt. Summed over a net it gives the bound
(9). -/
theorem cash_bound (hp : 2 ≤ p) (hj : 1 ≤ j) (hjp : j < p) (hg : 0 ≤ g)
    {e : Node 1 × Node 1}
    (h : IsMove (n*p) (duo p) e.1.1 e.2.1) (hv : Valid (duo p) e.1.1)
    (hi : 0 < e.1.1 1 ∧ e.1.1 1 < (n*p : ℕ)) :
    |tilt n p j e.1.1| ≤ 2*j+n-2 ∧
    (if Inside (n*p) e.2 then level n p j g e.2.1 else 0) - level n p j g e.1.1 +
      (-(1+2*g) + ((1+2*g)*p - (2+2*g-p)) * (if e.1.1 1 ≠ e.2.1 1 then 1 else 0)) ≤
        cash (n*p) g (tilt n p j) e := by
  obtain ⟨i,δ,hδ,hi₀,hin,hr,hs⟩ := step_cases hp h hv hi
  have hp₀ : 0 < p := by omega
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hJ : 1 ≤ span n j i δ := by unfold span; split <;> omega
  have hJ' : span n j i δ ≤ j := by unfold span; split <;> omega
  have hδ' : (δ : ℝ) = 1 ∨ (δ : ℝ) = -1 := by exact_mod_cast hδ
  have hδ₂ : (δ : ℝ)^2 = 1 := by rcases hδ' with h | h <;> rw [h] <;> norm_num
  have hδa : |(δ : ℝ)| = 1 := by rcases hδ' with h | h <;> rw [h] <;> norm_num
  -- the size of the position
  have size (l : ℕ) (h₀ : e.1.1 0 = i*p + δ*l) : |tilt n p j e.1.1| ≤ 2*j+n-2 := by
    rw [tilt_eq hp₀ hδ h₀ hr]
    have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi₀
    have h₂ : (i : ℝ) ≤ n-1 := by
      have : i ≤ n-1 := by omega
      exact_mod_cast this
    have h₃ : 0 ≤ min (span n j i δ : ℝ) l := by positivity
    have h₅ : (1 : ℝ) ≤ j := by exact_mod_cast hj
    by_cases ho : (i = 1 ∧ δ = -1) ∨ (i = n-1 ∧ δ = 1)
    · have h₄ : min (span n j i δ : ℝ) l ≤ j := (min_le_left _ _).trans (by exact_mod_cast hJ')
      generalize min (span n j i δ : ℝ) l = t at h₃ h₄ ⊢
      rw [abs_le]
      rcases hδ' with h | h <;> rw [h] <;> constructor <;> linarith
    · have h₄ : min (span n j i δ : ℝ) l ≤ 1 := by
        refine (min_le_left _ _).trans ?_
        rw [span,ite_eq_right ho]
        simp
      generalize min (span n j i δ : ℝ) l = t at h₃ h₄ ⊢
      push Not at ho
      rw [abs_le]
      rcases hδ with h | h <;> rw [h]
      · have : i ≤ n-2 := by have := fun h' => ho.2 h' h; omega
        have : (i : ℝ) ≤ n-2 := by exact_mod_cast this
        push_cast
        constructor <;> linarith
      · have : 2 ≤ i := by have := fun h' => ho.1 h' h; omega
        have : (2 : ℝ) ≤ i := by exact_mod_cast this
        push_cast
        constructor <;> linarith
  have inside (l : ℕ) (hl : l < p) (u : Node 1) (hu : u.1 0 = i*p + δ*l) : Inside (n*p) u := by
    unfold Inside
    rw [hu]
    have h₁ : (p : ℤ) ≤ i*p := by nlinarith
    have h₂ : i*p + p ≤ n*p := by nlinarith
    push_cast
    rcases hδ with h | h <;> rw [h] <;> constructor <;> omega
  have hC : 0 ≤ 1+2*g := by linarith
  rcases hs with ⟨l,hl,h₀,h₁,h₂⟩ | ⟨l,hl,h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · refine ⟨size l h₀,?_⟩
    have h₁' : e.2.1 0 = i*p + δ*(l+1 : ℕ) := by rw [h₁]; push_cast; ring
    unfold cash
    rw [ite_eq_left (inside _ hl _ h₁'),ite_eq_left (inside _ hl _ h₁'),
      ite_eq_right (by rw [hr,h₂]; simp),tilt_eq hp₀ hδ h₀ hr,tilt_eq hp₀ hδ h₁' h₂,
      level_eq hp₀ hδ h₀ hr,level_eq hp₀ hδ h₁' h₂,h₁]
    by_cases hs : l+1 ≤ span n j i δ
    · have e₁ : min (span n j i δ : ℝ) l = l := min_eq_right (by exact_mod_cast (by omega : l ≤ span n j i δ))
      have e₂ : min (span n j i δ : ℝ) (l+1 : ℕ) = l+1 := by
        rw [min_eq_right (by exact_mod_cast hs)]; push_cast; rfl
      rw [e₁,e₂,show 2*(i : ℝ) - n + 2*δ*(l+1) - (2*i - n + 2*δ*l) = 2*δ by ring,abs_mul,hδa]
      push_cast
      norm_num
      linear_combination (2 * (l+1 : ℝ)) * hδ₂
    · have e₁ : min (span n j i δ : ℝ) l = span n j i δ := min_eq_left (by exact_mod_cast (by omega : span n j i δ ≤ l))
      have e₂ : min (span n j i δ : ℝ) (l+1 : ℕ) = span n j i δ := min_eq_left (by exact_mod_cast (by omega : span n j i δ ≤ l+1))
      rw [e₁,e₂,sub_self,abs_zero]
      push_cast
      linarith
  · have h₀' : e.1.1 0 = i*p + δ*(l+1 : ℕ) := by rw [h₀]; push_cast; ring
    refine ⟨size _ h₀',?_⟩
    unfold cash
    rw [ite_eq_left (inside _ (by omega) _ h₁),ite_eq_left (inside _ (by omega) _ h₁),
      ite_eq_right (by rw [hr,h₂]; simp),tilt_eq hp₀ hδ h₀' hr,tilt_eq hp₀ hδ h₁ h₂,
      level_eq hp₀ hδ h₀' hr,level_eq hp₀ hδ h₁ h₂,h₁]
    by_cases hs : l+1 ≤ span n j i δ
    · have e₁ : min (span n j i δ : ℝ) l = l := min_eq_right (by exact_mod_cast (by omega : l ≤ span n j i δ))
      have e₂ : min (span n j i δ : ℝ) (l+1 : ℕ) = l+1 := by
        rw [min_eq_right (by exact_mod_cast hs)]; push_cast; rfl
      rw [e₁,e₂,show 2*(i : ℝ) - n + 2*δ*l - (2*i - n + 2*δ*(l+1)) = -(2*δ) by ring,abs_neg,
        abs_mul,hδa]
      push_cast
      norm_num
      linear_combination (-2 * (l : ℝ)) * hδ₂
    · have e₁ : min (span n j i δ : ℝ) l = span n j i δ := min_eq_left (by exact_mod_cast (by omega : span n j i δ ≤ l))
      have e₂ : min (span n j i δ : ℝ) (l+1 : ℕ) = span n j i δ := min_eq_left (by exact_mod_cast (by omega : span n j i δ ≤ l+1))
      rw [e₁,e₂,sub_self,abs_zero]
      push_cast
      linarith
  · have hc : ((p-1 : ℕ) : ℝ) = p-1 := by rw [Nat.cast_sub hp₀]; simp
    have h₀' : e.1.1 0 = i*p + δ*(p-1 : ℕ) := by rw [h₀,Nat.cast_sub hp₀]; simp
    refine ⟨size _ h₀',?_⟩
    have hspan : min (span n j i δ : ℝ) (p-1 : ℕ) = span n j i δ :=
      min_eq_left (by exact_mod_cast (by omega : span n j i δ ≤ p-1))
    have hne : e.1.1 1 ≠ e.2.1 1 := by
      rw [hr,h₂,ne_eq,mul_left_inj' (by omega)]
      omega
    rw [ite_eq_left hne]
    unfold cash
    by_cases ho : (i = 1 ∧ δ = -1) ∨ (i = n-1 ∧ δ = 1)
    · have hout : ¬ Inside (n*p) e.2 := by
        unfold Inside
        rw [h₁]
        rcases ho with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h,h'] <;> simp
      rw [ite_eq_right hout,ite_eq_right hout,tilt_eq hp₀ hδ h₀' hr,level_eq hp₀ hδ h₀' hr,
        hspan,h₁,hc,show span n j i δ = j from ite_eq_left ho]
      push_cast
      rcases ho with ⟨h,h'⟩ | ⟨h,h'⟩
      · rw [h,h']
        push_cast
        linarith
      · rw [h,h']
        push_cast
        linarith
    · have hsp : span n j i δ = 1 := ite_eq_right ho
      push Not at ho
      have hnext : 0 < i+δ ∧ i+δ < n := by
        rcases hδ with h | h
        · have := fun h' => ho.2 h' h; omega
        · have := fun h' => ho.1 h' h; omega
      have hinn : Inside (n*p) e.2 := by
        unfold Inside
        rw [h₁]
        push_cast
        exact ⟨mul_pos hnext.1 (by omega),mul_lt_mul_of_pos_right hnext.2 (by omega)⟩
      have h₁' : e.2.1 0 = (i+δ)*p + δ*(0 : ℕ) := by rw [h₁]; simp
      have e₀ : min (span n j (i+δ) δ : ℝ) (0 : ℕ) = 0 := by simp
      rw [ite_eq_left hinn,ite_eq_left hinn,tilt_eq hp₀ hδ h₀' hr,level_eq hp₀ hδ h₀' hr,
        tilt_eq hp₀ hδ h₁' h₂,level_eq hp₀ hδ h₁' h₂,hspan,hsp,e₀,hc]
      push_cast
      rw [show 2*((i : ℝ)+δ) - n + 2*δ*0 - (2*i - n + 2*δ*1) = 0 by ring,abs_zero]
      linear_combination (-(p : ℝ)) * hδ₂

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
