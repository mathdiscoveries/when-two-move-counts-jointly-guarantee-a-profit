/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Corridor

/-!
# One family of two-scale laws

The parameters are the drift `v` that remains at settlement and the initial label offset `e`. Between
the two outer corridors every attempt goes straight, and the masses of the attempts solve the balance
at every multiple of `p`. All forks are fair, so the only drift is `v` or `-v` at settlement.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {n p k : ℕ} {g v e : ℝ}

/-- Mass `m` leaves the multiple `i p` with label offset `o` in the two directions. -/
def split (p : ℕ) (g : ℝ) (i : ℤ) (o m : ℝ) : Arcs 1 :=
  fork m ((1+g+o)/(2*(1+g))) (hub p i o) (pt p i 1 1 (1+g)) (pt p i (-1) 1 (1+g))

/-- Straight attempts between `i p` and `(i+1) p` with the departures that follow their arrivals. -/
def link (p : ℕ) (g : ℝ) (i : ℤ) (X Y : ℝ) : Arcs 1 :=
  run p i 1 (1+g) X + split p g (i+1) (1+g-p) X +
    (run p (i+1) (-1) (1+g) Y + split p g i (p-1-g) Y)

theorem hub_out (hp : 0 < p) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) (i : ℤ) (o : ℝ) :
    hub p i o = pt p i δ 0 (δ*o) := by
  rw [pt_zero hp]
  rcases hδ with h | h <;> rw [h] <;> simp

theorem split_bal (hg : 0 ≤ g) (i : ℤ) (o m : ℝ) (ψ : Node 1 → ℝ) :
    pair (fun e => ψ e.2 - ψ e.1) (split p g i o m) =
      m * ((1+g+o)/(2*(1+g)) * ψ (pt p i 1 1 (1+g)) + (1+g-o)/(2*(1+g)) * ψ (pt p i (-1) 1 (1+g)) -
        ψ (hub p i o)) := by
  rw [split,pair_fork]
  have : 1+g ≠ 0 := by linarith
  field_simp
  ring

theorem split_drift (hg : 0 ≤ g) (i : ℤ) (o m : ℝ) (σ : Node 1 → ℝ) :
    pair (fun e => σ e.1 * (e.2.2 - e.1.2)) (split p g i o m) = 0 := by
  rw [split,pair_fork]
  simp only [pt,hub]
  have : 1+g ≠ 0 := by linarith
  push_cast
  field_simp
  ring

theorem split_mass (i : ℤ) (o m : ℝ) (φ : Node 1 × Node 1 → ℝ) (r : ℝ)
    (h : ∀ δ : ℤ, δ = 1 ∨ δ = -1 → φ (hub p i o,pt p i δ 1 (1+g)) = r) :
    pair φ (split p g i o m) = r*m := by
  rw [split,pair_fork,h 1 (.inl rfl),h (-1) (.inr rfl)]
  ring

theorem split_piece (hp : 2 ≤ p) (hg : 0 ≤ g) {i : ℤ} (hi : 0 < i ∧ i < n) {o m : ℝ} (ho : |o| ≤ g)
    (hm : 0 ≤ m) : Piece n p g (split p g i o m) := by
  have ho' := abs_le.mp ho
  have hG : 0 < 2*(1+g) := by linarith
  have t₁ : (1+g+o)/(2*(1+g)) ≤ 1 := by rw [div_le_one hG]; linarith
  have t₂ : 0 ≤ (1+g+o)/(2*(1+g)) := div_nonneg (by linarith) hG.le
  have one (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (r : ℝ) (hr : 0 ≤ r) :
      Piece n p g (Finsupp.single (hub p i o,pt p i δ 1 (1+g)) r) := by
    rw [hub_out (by omega) hδ]
    have hδo : |(δ : ℝ)*o - (0 : ℕ)| ≤ g := by
      rcases hδ with h | h <;> rw [h] <;> simpa using ho
    refine .single hr (pt_out hp hδ hi (by omega) _ _) (pt_good hp hδ hi (by omega) hδo)
      (pt_good hp hδ hi (by omega) (by rw [Nat.cast_one,add_sub_cancel_left,abs_of_nonneg hg]))
      (pt_label hδ ?_)
    rcases hδ with h | h <;> rw [h] <;> push_cast <;> linarith
  exact .add (one 1 (.inl rfl) _ (mul_nonneg hm t₂)) (one (-1) (.inr rfl) _ (mul_nonneg hm (by linarith)))

theorem run_drift (i δ : ℤ) (t m : ℝ) (σ : Node 1 → ℝ) :
    pair (fun e => σ e.1 * (e.2.2 - e.1.2)) (run p i δ t m) = 0 := by
  rw [pair_run,sum_eq_zero,mul_zero]
  intro l _
  simp [pt]

theorem run_count (hp : 2 ≤ p) (i δ : ℤ) (t m : ℝ) (φ : Node 1 × Node 1 → ℝ) (r s : ℝ)
    (h₁ : ∀ l, l+1 < p → φ (pt p i δ l t,pt p i δ (l+1) t) = r)
    (h₂ : φ (pt p i δ (p-1) t,pt p i δ p t) = s) :
    pair φ (run p i δ t m) = m * (r*(p-2) + s) := by
  obtain ⟨u,rfl⟩ : ∃ u, p = u+2 := ⟨p-2,by omega⟩
  rw [pair_run]
  simp only [show u+2-1 = u+1 by omega] at h₂ ⊢
  rw [sum_range_succ,h₂,sum_congr rfl fun l hl => h₁ (l+1) (by have := mem_range.mp hl; omega),
    sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

theorem link_bal (hp : 2 ≤ p) (hg : 0 ≤ g) (i : ℤ) (X Y : ℝ) (ψ : Node 1 → ℝ) :
    pair (fun e => ψ e.2 - ψ e.1) (link p g i X Y) =
      X * ((1+g+(1+g-p))/(2*(1+g)) * ψ (pt p (i+1) 1 1 (1+g)) +
        (1+g-(1+g-p))/(2*(1+g)) * ψ (pt p (i+1) (-1) 1 (1+g)) - ψ (pt p i 1 1 (1+g))) +
      Y * ((1+g+(p-1-g))/(2*(1+g)) * ψ (pt p i 1 1 (1+g)) +
        (1+g-(p-1-g))/(2*(1+g)) * ψ (pt p i (-1) 1 (1+g)) - ψ (pt p (i+1) (-1) 1 (1+g))) := by
  have e₁ : pt p i 1 p (1+g) = hub p (i+1) (1+g-p) := by rw [pt_end]; simp
  have e₂ : pt p (i+1) (-1) p (1+g) = hub p i (p-1-g) := by
    rw [pt_end]; congr 1
    · ring
    · push_cast; ring
  rw [link,map_add,map_add,map_add,split_bal hg,split_bal hg,run_bal hp,run_bal hp,e₁,e₂]
  ring

theorem link_drift (hg : 0 ≤ g) (i : ℤ) (X Y : ℝ) (σ : Node 1 → ℝ) :
    pair (fun e => σ e.1 * (e.2.2 - e.1.2)) (link p g i X Y) = 0 := by
  rw [link,map_add,map_add,map_add,split_drift hg,split_drift hg,run_drift,run_drift]
  simp

theorem link_piece (hp : 2 ≤ p) (hg : 0 ≤ g) (hgp : (p : ℝ) ≤ 2*g) (hgb : g ≤ p-1) {i : ℤ}
    (hi : 0 < i ∧ i+1 < n) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : Piece n p g (link p g i X Y) := by
  have h₁ : |1+g-1| ≤ g := by rw [add_sub_cancel_left,abs_of_nonneg hg]
  have h₂ : |1+g-p| ≤ g := by rw [abs_le]; constructor <;> linarith
  have h₃ : |(p : ℝ)-1-g| ≤ g := by rw [abs_le]; constructor <;> linarith
  exact .add (.add (run_piece hp (.inl rfl) ⟨hi.1,by omega⟩ ⟨by omega,by omega⟩ hX h₁ h₂)
    (split_piece hp hg ⟨by omega,by omega⟩ h₂ hX))
    (.add (run_piece hp (.inr rfl) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hY h₁ h₂)
      (split_piece hp hg ⟨by omega,by omega⟩ h₃ hY))

/-- Probability of settling at the upper end. -/
def upper (n p k : ℕ) (v e : ℝ) : ℝ := (e + p*k - v) / (p*n - 2*v)

/-- The net of the law with drift `v` and initial offset `e`. -/
def family (n p k : ℕ) (g v e : ℝ) : Arcs 1 :=
  let b := p-1-g
  let R := upper n p k v e
  ∑ i ∈ Ico 1 k, link p g i ((1-R)*(p*i+b-v)/(p-2*b)) ((1-R)*(p*i+p-b-v)/(p-2*b)) +
  ∑ i ∈ Ico k (n-1), link p g i (R*(p*(n-i)-b-v)/(p-2*b)) (R*(p*(n-i-1)+b-v)/(p-2*b)) +
  split p g 1 g ((1-R) * back p g v 1) + split p g (n-1) (-g) (R * back p g v 1) + split p g k e 1 +
  ((1-R) • outer p g v 1 (-1) + R • outer p g v (n-1) 1)

section Family
variable (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hgp : (p : ℝ) ≤ 2*g) (hgb : g ≤ p-1)
  (hv : 0 ≤ v) (hvb : v ≤ p-1-g) (he : |e| ≤ g)
include hn hp hk hkn hgp hgb hv hvb he

omit hn hgb hv in
theorem upper_mem : 0 < upper n p k v e ∧ upper n p k v e < 1 := by
  have h₁ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₃ : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have h₄ : (p : ℝ) ≤ p*k := le_mul_of_one_le_right (by linarith) h₂
  have h₅ : (p : ℝ)*k + p ≤ p*n := by nlinarith
  have h₆ := abs_le.mp he
  have h₇ : (0 : ℝ) < p*n - 2*v := by linarith
  unfold upper
  rw [div_lt_one h₇]
  exact ⟨div_pos (by linarith) h₇,by linarith⟩

theorem family_bal (ψ : Node 1 → ℝ) (hψ : ∀ u, ¬ Inside (n*p) u → ψ u = 0) :
    pair (fun e => ψ e.2 - ψ e.1) (family n p k g v e) + ψ (hub p k e) = 0 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : 1 ≤ g := by linarith
  obtain ⟨hR₀,hR₁⟩ := upper_mem hp hk hkn hgp hvb he
  have hγ : (p : ℝ) - 2*(p-1-g) ≠ 0 := by linarith
  have hG : 1+g ≠ 0 := by linarith
  have hC : 1+2*g ≠ 0 := by linarith
  have hRe : upper n p k v e * (p*n - 2*v) = e + p*k - v := by
    refine div_mul_cancel₀ _ ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (p : ℝ) ≤ p*n := le_mul_of_one_le_right (by linarith) this
    linarith
  obtain ⟨γ,hγ₃⟩ : ∃ γ : ℝ, g = (γ+p-2)/2 := ⟨2+2*g-p,by ring⟩
  have hγ₁ : (p : ℝ) - 2*(p-1-g) = γ := by rw [hγ₃]; ring
  have hγ₂ : 1+g = (γ+p)/2 := by rw [hγ₃]; ring
  have hγ₄ : γ ≠ 0 := hγ₁ ▸ hγ
  have hγ₅ : γ+p ≠ 0 := by intro h; rw [h] at hγ₂; exact hG (by rw [hγ₂]; simp)
  unfold family
  generalize upper n p k v e = R at *
  let EL : ℕ → ℝ := fun i => (1-R)/(2*(1+g)) * ((p*i-v-(1+g)) * ψ (pt p i 1 1 (1+g)) -
    (p*i-v+(1+g)) * ψ (pt p i (-1) 1 (1+g)))
  let ER : ℕ → ℝ := fun i => R/(2*(1+g)) * ((p*(n-i)-v+(1+g)) * ψ (pt p i 1 1 (1+g)) -
    (p*(n-i)-v-(1+g)) * ψ (pt p i (-1) 1 (1+g)))
  have hL (i : ℕ) : pair (fun e => ψ e.2 - ψ e.1) (link p g i ((1-R)*(p*i+(p-1-g)-v)/(p-2*(p-1-g)))
      ((1-R)*(p*i+p-(p-1-g)-v)/(p-2*(p-1-g)))) = EL (i+1) - EL i := by
    rw [link_bal hp (by linarith)]
    unfold EL
    push_cast
    generalize ψ (pt p i 1 1 (1+g)) = a₁
    generalize ψ (pt p i (-1) 1 (1+g)) = a₂
    generalize ψ (pt p (i+1) 1 1 (1+g)) = a₃
    generalize ψ (pt p (i+1) (-1) 1 (1+g)) = a₄
    rw [hγ₁,hγ₂,hγ₃]
    field_simp
    ring
  have hRi (i : ℕ) : pair (fun e => ψ e.2 - ψ e.1) (link p g i (R*(p*(n-i)-(p-1-g)-v)/(p-2*(p-1-g)))
      (R*(p*(n-i-1)+(p-1-g)-v)/(p-2*(p-1-g)))) = ER (i+1) - ER i := by
    rw [link_bal hp (by linarith)]
    unfold ER
    push_cast
    generalize ψ (pt p i 1 1 (1+g)) = a₁
    generalize ψ (pt p i (-1) 1 (1+g)) = a₂
    generalize ψ (pt p (i+1) 1 1 (1+g)) = a₃
    generalize ψ (pt p (i+1) (-1) 1 (1+g)) = a₄
    rw [hγ₁,hγ₂,hγ₃]
    field_simp
    ring
  have hs : back p g v 1 * (1+2*g) = p-v-g-1 := by
    rw [back,div_mul_cancel₀ _ hC,max_eq_left (by push_cast; linarith),Nat.cast_one]
  have t₁ : ψ (pt p 1 (-1) p p) = 0 := hψ _ (by rw [pt_end]; simp [Inside,hub])
  have t₂ : ψ (pt p (n-1) 1 p p) = 0 := hψ _ (by rw [pt_end]; simp [Inside,hub])
  have t₃ : pt p 1 (-1) 0 (-g) = hub p 1 g := by rw [pt_zero (by omega)]; simp
  have t₄ : pt p (n-1) 1 0 (-g) = hub p (n-1) (-g) := by rw [pt_zero (by omega)]; simp
  dsimp only
  rw [map_add,map_add,map_add,map_add,map_add,map_add,map_sum,map_sum,map_smul,map_smul,
    sum_congr rfl fun i _ => hL i,sum_congr rfl fun i _ => hRi i,
    sum_Ico_sub EL hk,sum_Ico_sub ER (show k ≤ n-1 by omega),
    split_bal (by linarith),split_bal (by linarith),split_bal (by linarith),
    outer_bal hg hv hvb hgp hp,outer_bal hg hv hvb hgp hp,t₁,t₂,t₃,t₄]
  unfold EL ER
  rw [show ((n-1 : ℕ) : ℤ) = n-1 by omega,Nat.cast_sub (show 1 ≤ n by omega)]
  push_cast
  generalize back p g v 1 = s at *
  generalize ψ (pt p 1 1 1 (1+g)) = a₁
  generalize ψ (pt p 1 (-1) 1 (1+g)) = a₂
  generalize ψ (pt p k 1 1 (1+g)) = a₃
  generalize ψ (pt p k (-1) 1 (1+g)) = a₄
  generalize ψ (pt p (n-1) 1 1 (1+g)) = a₅
  generalize ψ (pt p (n-1) (-1) 1 (1+g)) = a₆
  simp only [smul_eq_mul]
  field_simp
  linear_combination ((1-R)*(a₁-a₂) + R*(a₆-a₅)) * hs + (a₄ - a₃) * hRe

omit hgb hn hk hkn he in
theorem family_drift (σ : Node 1 → ℝ) :
    pair (fun e => σ e.1 * (e.2.2 - e.1.2)) (family n p k g v e) =
      (1 - upper n p k v e) * (σ (pt p 1 (-1) (p-1) (deep p g v (p-1))) * -v) +
        upper n p k v e * (σ (pt p (n-1) 1 (p-1) (deep p g v (p-1))) * v) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : 1 ≤ g := by linarith
  have hg₀ : 0 ≤ g := by linarith
  unfold family
  dsimp only
  rw [map_add,map_add,map_add,map_add,map_add,map_add,map_sum,map_sum,map_smul,map_smul,
    sum_eq_zero fun i _ => link_drift hg₀ _ _ _ σ,sum_eq_zero fun i _ => link_drift hg₀ _ _ _ σ,
    split_drift hg₀,split_drift hg₀,split_drift hg₀,
    outer_drift hg hv hvb hgp hp,outer_drift hg hv hvb hgp hp]
  simp

omit hv in
/-- Collects what `Piece.reach` needs about the family. -/
theorem family_piece : Piece n p g (family n p k g v e) ∧
    family n p k g v e (pt p 1 (-1) (p-1) (deep p g v (p-1)),pt p 1 (-1) p p) ≠ 0 ∧
    family n p k g v e (pt p (n-1) 1 (p-1) (deep p g v (p-1)),pt p (n-1) 1 p p) ≠ 0 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : 1 ≤ g := by linarith
  have hg₀ : 0 ≤ g := by linarith
  obtain ⟨hR₀,hR₁⟩ := upper_mem hp hk hkn hgp hvb he
  have hs := back_nonneg (p := p) (v := v) hg 1
  have hR₂ : 0 < 1 - upper n p k v e := by linarith
  have hR₁ : 0 ≤ 1 - upper n p k v e := hR₂.le
  have hγ : 0 < (p : ℝ) - 2*(p-1-g) := by linarith
  have hgg : |g| ≤ g := (abs_of_nonneg hg₀).le
  have h₁ := outer_piece (v := v) (n := n) (i := 1) hg hvb hgp hp (.inr rfl) ⟨by omega,by omega⟩
  have h₂ := outer_piece (v := v) (n := n) (i := n-1) hg hvb hgp hp (.inl rfl) ⟨by omega,by omega⟩
  have h₃ := h₁.1.smul hR₁
  have h₄ := h₂.1.smul hR₀.le
  suffices h : Piece n p g (family n p k g v e -
      ((1 - upper n p k v e) • outer p g v 1 (-1) + upper n p k v e • outer p g v (n-1) 1)) by
    rw [← sub_add_cancel (family n p k g v e)
      ((1 - upper n p k v e) • outer p g v 1 (-1) + upper n p k v e • outer p g v (n-1) 1)]
    exact ⟨h.add (h₃.add h₄),right_ne h.pos (h₃.add h₄).pos (left_ne h₃.pos h₄.pos
      (ne_smul hR₂.ne' h₁.2)),right_ne h.pos (h₃.add h₄).pos (right_ne h₃.pos h₄.pos
      (ne_smul hR₀.ne' h₂.2))⟩
  unfold family
  dsimp only
  rw [add_sub_cancel_right]
  refine .add (.add (.add (.add (.sum fun i hi => ?_) (.sum fun i hi => ?_)) ?_) ?_) ?_
  · obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have : (1 : ℝ) ≤ i := by exact_mod_cast h₁
    have : (p : ℝ) ≤ p*i := le_mul_of_one_le_right (by linarith) this
    exact link_piece hp hg₀ hgp hgb ⟨by omega,by omega⟩
      (div_nonneg (mul_nonneg hR₁ (by linarith)) hγ.le)
      (div_nonneg (mul_nonneg hR₁ (by linarith)) hγ.le)
  · obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have : (i : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : i+2 ≤ n)
    have : (p : ℝ) ≤ p*(n-i-1) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact link_piece hp hg₀ hgp hgb ⟨by omega,by omega⟩
      (div_nonneg (mul_nonneg hR₀.le (by linarith)) hγ.le)
      (div_nonneg (mul_nonneg hR₀.le (by linarith)) hγ.le)
  · exact split_piece hp hg₀ ⟨by omega,by omega⟩ hgg (mul_nonneg hR₁ hs)
  · exact split_piece hp hg₀ ⟨by omega,by omega⟩ (by rwa [abs_neg]) (mul_nonneg hR₀.le hs)
  · exact split_piece hp hg₀ ⟨by omega,by omega⟩ he zero_le_one

end Family

section Counts
variable {i δ : ℤ}

theorem price_change (hδ : δ = 1 ∨ δ = -1) (l : ℕ) (s t : ℝ) :
    (pt p i δ l s).1 0 ≠ (pt p i δ (l+1) t).1 0 := by
  simp only [pt,Matrix.cons_val_zero]
  push_cast
  rcases hδ with h | h <;> rw [h] <;> omega

theorem coarse_same {l m : ℕ} (hl : l < p) (hm : m < p) (s t : ℝ) :
    (pt p i δ l s).1 1 = (pt p i δ m t).1 1 := by
  simp [pt,hl,hm]

theorem coarse_change (hp : 2 ≤ p) (hδ : δ = 1 ∨ δ = -1) (s t : ℝ) :
    (pt p i δ (p-1) s).1 1 ≠ (pt p i δ p t).1 1 := by
  simp only [pt,Matrix.cons_val_one,Matrix.cons_val_zero,lt_irrefl,ite_false,
    ite_eq_left (show p-1 < p by omega)]
  rw [ne_eq,mul_left_inj' (by omega)]
  omega

theorem link_steps (hp : 2 ≤ p) (i : ℤ) (X Y : ℝ) : count 0 (link p g i X Y) = p*(X+Y) := by
  have hr (i δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (m : ℝ) : count 0 (run p i δ (1+g) m) = m*(1*(p-2)+1) :=
    run_count hp _ _ _ _ _ _ _ (fun l _ => ite_eq_left (price_change hδ l _ _))
      (by have := price_change (i := i) hδ (p-1) (p := p) (1+g) (1+g)
          rw [Nat.sub_add_cancel (by omega)] at this
          exact ite_eq_left this)
  have hs (i : ℤ) (o m : ℝ) : count 0 (split p g i o m) = 1*m :=
    split_mass _ _ _ _ _ fun δ hδ => ite_eq_left (by
      rw [hub_out (by omega) hδ]; exact price_change hδ 0 _ _)
  rw [link,map_add,map_add,map_add,hr _ _ (.inl rfl),hr _ _ (.inr rfl),hs,hs]
  ring

theorem link_moves (hp : 2 ≤ p) (i : ℤ) (X Y : ℝ) : count 1 (link p g i X Y) = X+Y := by
  have hr (i δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (m : ℝ) : count 1 (run p i δ (1+g) m) = m*(0*(p-2)+1) :=
    run_count hp _ _ _ _ _ _ _
      (fun l hl => ite_eq_right (not_not.mpr (coarse_same (by omega) hl _ _)))
      (ite_eq_left (coarse_change hp hδ _ _))
  have hs (i : ℤ) (o m : ℝ) : count 1 (split p g i o m) = 0*m :=
    split_mass _ _ _ _ _ fun δ hδ => ite_eq_right (not_not.mpr (by
      rw [hub_out (by omega) hδ]; exact coarse_same (by omega) (by omega) _ _))
  rw [link,map_add,map_add,map_add,hr _ _ (.inl rfl),hr _ _ (.inr rfl),hs,hs]
  ring

variable (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hgp : (p : ℝ) ≤ 2*g)
  (hv : 0 ≤ v) (hvb : v ≤ p-1-g) (he : |e| ≤ g)
include hn hp hk hkn hgp hv hvb he

omit he in
theorem family_moves : count 1 (family n p k g v e) =
    (p*(k*(n-k)) + e*(n-2*k) - 2*(p-1-g) - (n-2)*v) / (p-2*(p-1-g)) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : 1 ≤ g := by linarith
  have hγ : (p : ℝ) - 2*(p-1-g) ≠ 0 := by linarith
  have hRe : upper n p k v e * (p*n - 2*v) = e + p*k - v := by
    refine div_mul_cancel₀ _ ?_
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : (p : ℝ) ≤ p*n := le_mul_of_one_le_right (by linarith) this
    linarith
  have hs (i : ℤ) (o m : ℝ) : count 1 (split p g i o m) = 0*m :=
    split_mass _ _ _ _ _ fun δ hδ => ite_eq_right (not_not.mpr (by
      rw [hub_out (by omega) hδ]; exact coarse_same (by omega) (by omega) _ _))
  have ho (i δ : ℤ) (hδ : δ = 1 ∨ δ = -1) : count 1 (outer p g v i δ) =
      0 * (p - 2 + 2 * ∑ l ∈ Ico 1 p, back p g v l - back p g v 1) + 1 :=
    outer_count hg hv hp _ _
      (fun l s t hl => ite_eq_right (not_not.mpr (coarse_same (by omega) hl _ _)))
      (fun l s t hl => ite_eq_right (not_not.mpr (coarse_same hl (by omega) _ _)))
      (fun s t => ite_eq_left (coarse_change hp hδ _ _))
  unfold family
  dsimp only
  generalize upper n p k v e = R at *
  let A : ℕ → ℝ := fun i => (1-R)*(p*i^2-2*v*i)/(p-2*(p-1-g))
  let B : ℕ → ℝ := fun i => -(R*(p*(n-i)^2-2*v*(n-i))/(p-2*(p-1-g)))
  have hA (i : ℕ) : (1-R)*(p*i+(p-1-g)-v)/(p-2*(p-1-g)) + (1-R)*(p*i+p-(p-1-g)-v)/(p-2*(p-1-g)) =
      A (i+1) - A i := by unfold A; push_cast; ring
  have hB (i : ℕ) : R*(p*(n-i)-(p-1-g)-v)/(p-2*(p-1-g)) + R*(p*(n-i-1)+(p-1-g)-v)/(p-2*(p-1-g)) =
      B (i+1) - B i := by unfold B; push_cast; ring
  rw [map_add,map_add,map_add,map_add,map_add,map_add,map_sum,map_sum,map_smul,map_smul,
    sum_congr rfl fun i _ => (link_moves hp _ _ _).trans (hA i),
    sum_congr rfl fun i _ => (link_moves hp _ _ _).trans (hB i),
    sum_Ico_sub A hk,sum_Ico_sub B (show k ≤ n-1 by omega),hs,hs,hs,
    ho _ _ (.inl rfl),ho _ _ (.inr rfl),eq_div_iff hγ]
  unfold A B
  rw [Nat.cast_sub (show 1 ≤ n by omega)]
  simp only [smul_eq_mul]
  push_cast
  generalize hγd : (p : ℝ) - 2*(p-1-g) = γ at *
  field_simp
  linear_combination ((n : ℝ)-2*k) * hRe - hγd

omit hn hk hkn he in
theorem family_steps : count 0 (family n p k g v e) =
    p * count 1 (family n p k g v e) + 2 * ∑ l ∈ Ico 1 p, back p g v l := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : 1 ≤ g := by linarith
  have hs (i : ℤ) (o m : ℝ) : count 0 (split p g i o m) = 1*m :=
    split_mass _ _ _ _ _ fun δ hδ => ite_eq_left (by
      rw [hub_out (by omega) hδ]; exact price_change hδ 0 _ _)
  have hs' (i : ℤ) (o m : ℝ) : count 1 (split p g i o m) = 0*m :=
    split_mass _ _ _ _ _ fun δ hδ => ite_eq_right (not_not.mpr (by
      rw [hub_out (by omega) hδ]; exact coarse_same (by omega) (by omega) _ _))
  have ho (i δ : ℤ) (hδ : δ = 1 ∨ δ = -1) : count 0 (outer p g v i δ) =
      1 * (p - 2 + 2 * ∑ l ∈ Ico 1 p, back p g v l - back p g v 1) + 1 :=
    outer_count hg hv hp _ _
      (fun l s t _ => ite_eq_left (price_change hδ l _ _))
      (fun l s t _ => ite_eq_left (price_change hδ l _ _).symm)
      (fun s t => by
        have := price_change (i := i) hδ (p-1) (p := p) s t
        rw [Nat.sub_add_cancel (by omega)] at this
        exact ite_eq_left this)
  have ho' (i δ : ℤ) (hδ : δ = 1 ∨ δ = -1) : count 1 (outer p g v i δ) =
      0 * (p - 2 + 2 * ∑ l ∈ Ico 1 p, back p g v l - back p g v 1) + 1 :=
    outer_count hg hv hp _ _
      (fun l s t hl => ite_eq_right (not_not.mpr (coarse_same (by omega) hl _ _)))
      (fun l s t hl => ite_eq_right (not_not.mpr (coarse_same hl (by omega) _ _)))
      (fun s t => ite_eq_left (coarse_change hp hδ _ _))
  unfold family
  dsimp only
  simp only [map_add,map_sum,map_smul,smul_eq_mul,hs,hs',ho _ _ (.inl rfl),ho _ _ (.inr rfl),
    ho' _ _ (.inl rfl),ho' _ _ (.inr rfl),link_steps hp,link_moves hp,← mul_sum]
  ring

end Counts

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
