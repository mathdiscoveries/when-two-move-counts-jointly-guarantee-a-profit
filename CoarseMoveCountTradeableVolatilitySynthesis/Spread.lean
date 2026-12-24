/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramNet

/-!
# Moving a price to listed labels

A shadow price between two neighbouring listed labels is replaced by those two labels, with the
weights that keep its mean. Since all later labels are listed, the later mass can be divided
between the two labels so that each keeps its conditional mean.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L : ℕ} {η : Node L →₀ ℝ} {a b s p : ℝ} {v : Fin (L+1) → ℤ}

/-- The mass `κ` leaving from one node. -/
def fan (o : Node L) (κ : Node L →₀ ℝ) : Arcs L := κ.mapDomain fun w => (o,w)

theorem pair_fan (φ : Node L × Node L → ℝ) (o : Node L) (κ : Node L →₀ ℝ) :
    pair φ (fan o κ) = pair (fun w => φ (o,w)) κ :=
  Finsupp.linearCombination_mapDomain ℝ _ _

theorem fan_nonneg (o : Node L) {κ : Node L →₀ ℝ} (hκ : ∀ u, 0 ≤ κ u) (e) : 0 ≤ fan o κ e := by
  unfold fan Finsupp.mapDomain
  rw [Finsupp.sum_apply]
  apply sum_nonneg
  intro w _
  dsimp only
  rw [Finsupp.single_apply]
  split
  · exact hκ w
  · exact le_rfl

/-- Both parts take constant fractions of the mass at or below `a` and of the mass at or above `b`,
which leaves a linear system for two unknown fractions. -/
theorem halve (hη : ∀ u, 0 ≤ η u) (hsa : a < s) (hsb : s < b) (hp : pair (fun _ => 1) η = p)
    (hm : pair Prod.snd η = p * s) (hgap : ∀ u, η u ≠ 0 → u.2 ≤ a ∨ b ≤ u.2) :
    ∃ κ ξ : Node L →₀ ℝ, (∀ u, 0 ≤ κ u) ∧ (∀ u, 0 ≤ ξ u) ∧ κ + ξ = η ∧
      pair (fun _ => 1) κ = p * ((b-s)/(b-a)) ∧
      pair Prod.snd κ = p * ((b-s)/(b-a)) * a := by
  let C : Node L → Prop := fun u => u.2 ≤ a
  let A := η.filter C
  let B := η.filter fun u => ¬ C u
  have hAB : A + B = η := Finsupp.filter_add_filter_not _ _
  have hA (u) : 0 ≤ A u := by
    rw [Finsupp.filter_apply]; split
    · exact hη u
    · exact le_rfl
  have hB (u) : 0 ≤ B u := by
    rw [Finsupp.filter_apply]; split
    · exact hη u
    · exact le_rfl
  have hAs (u) (hu : A u ≠ 0) : u.2 ≤ a := by
    by_contra hn
    exact hu (Finsupp.filter_apply_neg _ _ hn)
  have hBs (u) (hu : B u ≠ 0) : b ≤ u.2 := by
    have hn : ¬ C u := fun hc => hu (Finsupp.filter_apply_neg _ _ (not_not.mpr hc))
    refine (hgap u ?_).resolve_left hn
    rwa [show B u = η u from Finsupp.filter_apply_pos (fun u => ¬ C u) _ hn] at hu
  set l := pair (fun _ => (1 : ℝ)) A
  set u := pair (fun _ => (1 : ℝ)) B
  set x := pair Prod.snd A
  set y := pair Prod.snd B
  have hl : 0 ≤ l := pair_nonneg hA fun _ _ => zero_le_one
  have hu : 0 ≤ u := pair_nonneg hB fun _ _ => zero_le_one
  have hx : x ≤ a * l := by
    rw [← pair_mul]
    exact pair_mono hA fun u hu => by simpa using hAs u hu
  have hy : b * u ≤ y := by
    rw [← pair_mul]
    exact pair_mono hB fun u hu => by simpa using hBs u hu
  have zero {F : Node L →₀ ℝ} (hF : ∀ u, 0 ≤ F u) (h : pair (fun _ => (1 : ℝ)) F = 0) :
      pair Prod.snd F = 0 := by
    have : F = 0 := by
      ext e
      by_contra hn
      exact (pair_pos hF (fun _ _ => zero_le_one) hn one_pos).ne' h
    rw [this,map_zero]
  have h₁ : l + u = p := by rw [← hp,← hAB,map_add]
  have h₂ : x + y = p * s := by rw [← hm,← hAB,map_add]
  have hD : 0 < b - a := by linarith
  set r := (b-s)/(b-a) with hr
  have hr₀ : 0 ≤ r := div_nonneg (by linarith) hD.le
  have hrs : r * a + (1-r) * b = s := by rw [hr]; field_simp; ring
  have hr₁ : r ≤ 1 := by rw [hr,div_le_one hD]; linarith
  -- the two parts of the mass on each side are constant multiples
  have hT : ∃ X Y : ℝ, 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ X*l+Y*u = p*r ∧ X*x+Y*y = p*r*a := by
    by_cases hz : l * u = 0
    · have hp₀ : p = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · have : u * (b - s) ≤ 0 := by
            have hx' : x = 0 := zero hA h
            rw [h,zero_add] at h₁
            rw [← h₁] at h₂
            linarith
          have := nonpos_of_mul_nonpos_left this (by linarith)
          linarith
        · have : l * (s - a) ≤ 0 := by
            have hy' : y = 0 := zero hB h
            rw [h,add_zero] at h₁
            rw [← h₁] at h₂
            linarith
          have := nonpos_of_mul_nonpos_left this (by linarith)
          linarith
      exact ⟨0,0,le_rfl,zero_le_one,le_rfl,zero_le_one,by simp [hp₀],by simp [hp₀]⟩
    have hl' : 0 < l := hl.lt_of_ne' (left_ne_zero_of_mul hz)
    have hu' : 0 < u := hu.lt_of_ne' (right_ne_zero_of_mul hz)
    have hp' : 0 ≤ p := by linarith
    have hΔ : 0 < l*y - u*x := by
      have h₃ := mul_le_mul_of_nonneg_left hy hl
      have h₄ := mul_le_mul_of_nonneg_left hx hu
      have h₅ := mul_pos (mul_pos hl' hu') hD
      linarith
    have e₁ : p*r*(y-a*u) + p*(1-r)*(y-b*u) = l*y-u*x := by
      have : p*r*(y-a*u) + p*(1-r)*(y-b*u) = p*y - u*(p*(r*a+(1-r)*b)) := by ring
      rw [this,hrs,← h₂,← h₁]; ring
    have e₂ : p*r*(a*l-x) + p*(1-r)*(b*l-x) = l*y-u*x := by
      have : p*r*(a*l-x) + p*(1-r)*(b*l-x) = l*(p*(r*a+(1-r)*b)) - p*x := by ring
      rw [this,hrs,← h₂,← h₁]; ring
    have q₁ : 0 ≤ p*r := mul_nonneg hp' hr₀
    have q₂ : 0 ≤ p*(1-r) := mul_nonneg hp' (by linarith)
    have hau : a*u ≤ b*u := mul_le_mul_of_nonneg_right (by linarith) hu
    have hal : a*l ≤ b*l := mul_le_mul_of_nonneg_right (by linarith) hl
    refine ⟨p*r*(y-a*u)/(l*y-u*x),p*r*(a*l-x)/(l*y-u*x),
      div_nonneg (mul_nonneg q₁ (by linarith)) hΔ.le,?_,
      div_nonneg (mul_nonneg q₁ (by linarith)) hΔ.le,?_,?_,?_⟩
    · rw [div_le_one hΔ]
      linarith [mul_nonneg q₂ (show 0 ≤ y-b*u by linarith)]
    · rw [div_le_one hΔ]
      linarith [mul_nonneg q₂ (show 0 ≤ b*l-x by linarith)]
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hΔ.ne']
      ring
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hΔ.ne']
      ring
  obtain ⟨X,Y,hX,hX',hY,hY',e₁,e₂⟩ := hT
  refine ⟨X • A + Y • B,(1-X) • A + (1-Y) • B,fun u => ?_,fun u => ?_,?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg hX (hA u)) (mul_nonneg hY (hB u))
  · exact add_nonneg (mul_nonneg (by linarith) (hA u)) (mul_nonneg (by linarith) (hB u))
  · rw [← hAB]; module
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; exact e₁
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; exact e₂

/-- The mass `p` at the price `s`, moved to the labels `a ≤ s ≤ b`. -/
def share (v : Fin (L+1) → ℤ) (a b s p : ℝ) : Node L →₀ ℝ :=
  Finsupp.single (v,a) (p * ((b-s)/(b-a))) + Finsupp.single (v,b) (p * (1-(b-s)/(b-a)))

theorem pair_share (ψ : Node L → ℝ) : pair ψ (share v a b s p) =
    p * ((b-s)/(b-a)) * ψ (v,a) + p * (1-(b-s)/(b-a)) * ψ (v,b) := by
  rw [share,map_add,pair_single,pair_single]

theorem share_ratio (hsa : a ≤ s) (hsb : s ≤ b) : 0 ≤ (b-s)/(b-a) ∧ (b-s)/(b-a) ≤ 1 := by
  rcases (hsa.trans hsb).eq_or_lt with h | h
  · simp [h]
  · exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩

theorem share_nonneg (hsa : a ≤ s) (hsb : s ≤ b) (hp : 0 ≤ p) (u) : 0 ≤ share v a b s p u := by
  obtain ⟨h₁,h₂⟩ := share_ratio hsa hsb
  have h (u u' : Node L) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Finsupp.single u r u' := by
    rw [Finsupp.single_apply]; split
    · exact hr
    · exact le_rfl
  exact add_nonneg (h _ _ (mul_nonneg hp h₁)) (h _ _ (mul_nonneg hp (by linarith)))

theorem share_ne {u : Node L} (h : share v a b s p u ≠ 0) : u.1 = v ∧ (u.2 = a ∨ u.2 = b) := by
  rcases add_ne h with h | h
  · have := (Finsupp.single_apply_ne_zero.mp h).1
    simp [this]
  · have := (Finsupp.single_apply_ne_zero.mp h).1
    simp [this]

theorem share_mass : pair (fun _ => 1) (share v a b s p) = p := by
  rw [pair_share]; ring

theorem share_mean (hsa : a ≤ s) (hsb : s ≤ b) : pair Prod.snd (share v a b s p) = p * s := by
  rw [pair_share]
  rcases (hsa.trans hsb).eq_or_lt with h | h
  · have : s = b := by linarith
    simp [h,this]
  · have : b - a ≠ 0 := by linarith
    field_simp
    ring

theorem share_point (ψ : Node L → ℝ) (hs : s = a ∨ s = b) (hsa : a ≤ s) (hsb : s ≤ b) :
    pair ψ (share v a b s p) = p * ψ (v,s) := by
  rw [pair_share]
  rcases (hsa.trans hsb).eq_or_lt with h | h
  · have : s = b := by linarith
    simp [h,this]
  · have : b - a ≠ 0 := by linarith
    rcases hs with rfl | rfl
    · rw [div_self this]; ring
    · simp

/-- Used to read off the support of a net from its marginals. -/
theorem marginal_ne {J : Arcs L} {ν : Node L →₀ ℝ} {k : Node L × Node L → Node L}
    (hJ : ∀ e, 0 ≤ J e) (h : ∀ ψ : Node L → ℝ, pair (fun e => ψ (k e)) J = pair ψ ν) {e}
    (he : J e ≠ 0) : ν (k e) ≠ 0 := by
  have h₁ := h fun u => if u = k e then 1 else 0
  have h₂ : pair (fun u => if u = k e then (1 : ℝ) else 0) ν = ν (k e) := by
    rw [pair_eq]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq']
    split
    · rfl
    · rename_i hn; exact (Finsupp.notMem_support_iff.mp hn).symm
  rw [← h₂,← h₁]
  exact (pair_pos hJ (fun e _ => by split <;> norm_num) he (by simp)).ne'

/-- The construction that replaces the choice of a price list by duality in Section 3 when a shadow
price is moved onto the labels of the program. -/
theorem spread (v : Fin (L+1) → ℤ) (hη : ∀ u, 0 ≤ η u) (hsa : a ≤ s) (hsb : s ≤ b)
    (hp : pair (fun _ => 1) η = p) (hgap : ∀ u, η u ≠ 0 → u.2 ≤ a ∨ b ≤ u.2)
    (hs : (s = a ∨ s = b) ∨ pair Prod.snd η = p * s) :
    ∃ J : Arcs L, (∀ e, 0 ≤ J e) ∧
      (∀ ψ : Node L → ℝ, pair (fun e => ψ e.1) J = pair ψ (share v a b s p)) ∧
      (∀ ψ : Node L → ℝ, pair (fun e => ψ e.2) J = pair ψ η) ∧
      CostLe J |pair Prod.snd η - p * s| := by
  by_cases hs' : s = a ∨ s = b
  · refine ⟨fan (v,s) η,fan_nonneg _ hη,fun ψ => ?_,fun ψ => pair_fan _ _ _,fun ε hε => ?_⟩
    · rw [pair_fan,share_point ψ hs' hsa hsb,← hp,mul_comm,← pair_mul]
      simp
    · have : pair (fun e : Node L × Node L => ε e.1 * (e.2.2 - e.1.2)) (fan (v,s) η) =
          ε (v,s) * (pair Prod.snd η - p * s) := by
        rw [pair_fan]
        change pair (fun w : Node L => ε (v,s) * (w.2 - s)) η = _
        rw [pair_mul,pair_sub,← hp,mul_comm (pair _ η),← pair_mul]
        simp
      rw [this]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hε _)
  · have hm := hs.resolve_left hs'
    push Not at hs'
    have h₁ : a < s := hsa.lt_of_ne' hs'.1
    have h₂ : s < b := hsb.lt_of_ne hs'.2
    obtain ⟨κ,ξ,hκ,hξ,he,hκ₁,hκ₂⟩ := halve hη h₁ h₂ hp hm hgap
    have hD : b - a ≠ 0 := by linarith
    have hξ₁ : pair (fun _ => 1) ξ = p * (1-(b-s)/(b-a)) := by
      have := hp
      rw [← he,map_add,hκ₁] at this
      linarith
    have hξ₂ : pair Prod.snd ξ = p * (1-(b-s)/(b-a)) * b := by
      have := hm
      rw [← he,map_add,hκ₂] at this
      have h' : p * ((b-s)/(b-a)) * a + p * (1-(b-s)/(b-a)) * b = p * s := by
        field_simp; ring
      linarith
    refine ⟨fan (v,a) κ + fan (v,b) ξ,fun e => add_nonneg (fan_nonneg _ hκ e) (fan_nonneg _ hξ e),
      fun ψ => ?_,fun ψ => ?_,fun ε _ => ?_⟩
    · have hc (o : Node L) (ζ : Node L →₀ ℝ) : pair (fun e => ψ e.1) (fan o ζ) =
          pair (fun _ => 1) ζ * ψ o := by
        rw [pair_fan,mul_comm,← pair_mul]; simp
      rw [map_add,hc,hc,hκ₁,hξ₁,pair_share]
    · rw [map_add,pair_fan,pair_fan,← map_add,he]
    · have hc (o : Node L) (ζ : Node L →₀ ℝ) :
          pair (fun e : Node L × Node L => ε e.1 * (e.2.2 - e.1.2)) (fan o ζ) =
          ε o * (pair Prod.snd ζ - pair (fun _ => 1) ζ * o.2) := by
        rw [pair_fan]
        change pair (fun w : Node L => ε o * (w.2 - o.2)) ζ = _
        rw [pair_mul,pair_sub,mul_comm (pair _ ζ),← pair_mul]
        simp
      rw [map_add,hc,hc,hκ₁,hξ₁,hκ₂,hξ₂]
      simp

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
