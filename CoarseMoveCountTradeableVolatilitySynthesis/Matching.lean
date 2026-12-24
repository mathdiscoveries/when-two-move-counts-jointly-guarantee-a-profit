/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Family
public import CoarseMoveCountTradeableVolatilitySynthesis.Loop
public import CoarseMoveCountTradeableVolatilitySynthesis.Combined

/-!
# Laws that match the two-scale bounds

The family is lifted from the unit grid to ticks. Round trips at the start with a constant label raise
the coarse mean, or the fine mean alone, without any cost. This uses that the cost is at least half
the coarse spacing and at most the difference of the two spacings.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {n p k h : ℕ} {c g v e f μ θ φ : ℝ}

/-- The coarse mean of the family. -/
noncomputable def moves (n p k : ℕ) (g v e : ℝ) : ℝ :=
  (p*(k*(n-k)) + e*(n-2*k) - 2*(p-1-g) - (n-2)*v) / (p-2*(p-1-g))

/-- Expected number of returns in the outer corridors. -/
noncomputable def returns (p : ℕ) (g v : ℝ) : ℝ := ∑ l ∈ Ico 1 p, back p g v l

theorem unit_grid (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) :
    IsGrid (n*p) (k*p) (duo p) := by
  have := pair_grid (h := 1) hn hp hk hkn le_rfl
  simp only [mul_one] at this
  exact this

/-- Lifts the family to ticks and inserts the round trips of Section 9. -/
theorem family_attain (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h)
    (hgp : (p : ℝ) ≤ 2*g) (hgb : g ≤ p-1) (hv : 0 ≤ v) (hvb : v ≤ p-1-g) (he : |e| ≤ g)
    (hθ : 0 ≤ θ) (hφ : 0 ≤ φ)
    (hσ : θ = 0 ∨ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (0 < k+σ ∧ k+σ < n) ∧ e = σ*g) :
    Attain (n*(p*h)) (k*(p*h)) ![h,p*h] (h*g)
      ![p*(moves n p k g v e + 2*θ) + 2*(returns p g v + φ),moves n p k g v e + 2*θ] (h*v) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : 1 ≤ g := by linarith
  have hp₀ : 0 < p := by omega
  have he' := abs_le.mp he
  have hgrid := unit_grid hn hp hk hkn
  have hq : duo p 0 = 1 := rfl
  have hpc := family_piece hn hp hk hkn hgp hgb hvb he
  obtain ⟨hR₀,hR₁⟩ := upper_mem hp hk hkn hgp hvb he
  let F := family n p k g v e
  let o := hub p k e
  have ho : o = ((fun _ => ((k*p : ℕ) : ℤ)),((k*p : ℕ) : ℝ) + e) := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;> simp [o,hub]
    · simp [o,hub]
  have hoi : Inside (n*p) o := by
    rw [ho]
    change 0 < ((k*p : ℕ) : ℤ) ∧ ((k*p : ℕ) : ℤ) < (n*p : ℕ)
    exact_mod_cast And.intro hgrid.start_pos hgrid.start_lt
  have hog : Good (n*p) g o := by
    refine ⟨?_,fun h => absurd hoi h⟩
    rw [ho]
    simpa using he
  have hnet : IsNet (n*p) (duo p) g F (Finsupp.single o 1) := by
    refine ⟨hpc.1.pos,fun u => ?_,hpc.1.move,hpc.1.good,fun u hu => ?_,fun ψ hψ => ?_⟩
    · rw [Finsupp.single_apply]; split <;> norm_num
    · rw [(Finsupp.single_apply_ne_zero.mp hu).1]; exact ⟨hoi,hog⟩
    · rw [pair_single,one_mul]
      exact family_bal hn hp hk hkn hgp hgb hv hvb he ψ hψ
  have hreach : Reach F (Finsupp.single o 1) := by
    refine hpc.1.reach hnet fun σ hσ => ?_
    rw [family_drift hp hgp hv hvb,hσ _ hpc.2.1 ?_,hσ _ hpc.2.2 ?_]
    · simp
    · rw [pt_end]; simp [Inside,hub]
    · rw [pt_end]; simp [Inside,hub]
  have hcost : CostLe F v := by
    intro σ hσ
    change pair _ (family n p k g v e) ≤ v
    rw [family_drift hp hgp hv hvb]
    generalize upper n p k v e = R at *
    have h₁ := abs_le.mp (hσ (pt p 1 (-1) (p-1) (deep p g v (p-1))))
    have h₂ := abs_le.mp (hσ (pt p (n-1) 1 (p-1) (deep p g v (p-1))))
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁.1 hv) (sub_pos.mpr hR₁).le
    have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂.2 hv) hR₀.le
    linarith
  -- fine round trips toward the label
  obtain ⟨δ,hδ,hδe⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ |e - δ| ≤ g := by
    rcases le_total 0 e with h | h
    · exact ⟨1,.inl rfl,by rw [abs_le]; push_cast; constructor <;> linarith⟩
    · exact ⟨-1,.inr rfl,by rw [abs_le]; push_cast; constructor <;> linarith⟩
  have habs : |(δ : ℝ)| = 1 := by rcases hδ with h | h <;> rw [h] <;> simp
  have hpk : (p : ℤ) ≤ k*p := by exact_mod_cast Nat.le_mul_of_pos_left p hk
  have hpn : (k : ℤ)*p + p ≤ n*p := by
    have : (k+1)*p ≤ n*p := Nat.mul_le_mul_right p hkn
    have : (k : ℤ)*p + p ≤ n*p := by zify at this; linarith
    exact this
  obtain ⟨A,hA₁,hA₂,hA₃,_,hA₅⟩ := loop_net (g := g) hgrid hq 0 (z := k*p+δ)
    (by push_cast; rcases hδ with h | h <;> rw [h] <;> constructor <;> omega)
    (fun i hi => by rw [Fin.le_zero_iff.mp hi]; simp [duo])
    (fun i hi => by
      have : i = 1 := by
        fin_cases i
        · exact absurd hi (lt_irrefl _)
        · rfl
      rw [this]
      push_cast
      rw [add_sub_cancel_left]
      change |δ| < (p : ℤ)
      rcases hδ with h | h <;> rw [h] <;> norm_num <;> omega)
    (s := ((k*p : ℕ) : ℝ) + e) (by rwa [add_sub_cancel_left])
    (by push_cast; rwa [add_sub_add_left_eq_sub])
  rw [← ho] at hA₃
  have a₀ : count 0 A = 2 := by
    have := hA₅ 0
    rw [ite_eq_left le_rfl] at this
    push_cast at this
    rw [add_sub_cancel_left,habs] at this
    simpa [duo] using this
  have a₁ : count 1 A = 0 := by
    have := hA₅ 1
    rw [ite_eq_right (by decide)] at this
    exact (mul_eq_zero.mp this).resolve_left (by change (p : ℝ) ≠ 0; linarith)
  -- coarse round trips, needed only if `θ > 0`
  obtain ⟨B,hB₁,hB₂,hB₃,b₀,b₁⟩ : ∃ B : Arcs 1, IsNet (n*p) (duo p) g B 0 ∧ CostLe B 0 ∧ From B o ∧
      count 0 B = p*(2*θ) ∧ count 1 B = 2*θ := by
    rcases hσ with rfl | ⟨σ,hσ,hin,hσe⟩
    · exact ⟨0,.zero,.zero,fun _ _ _ e he => absurd rfl he,by simp,by simp⟩
    have hab : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
    have hσ₂ : (σ : ℝ)^2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    obtain ⟨B,h₁,h₂,h₃,_,h₅⟩ := loop_net (g := g) hgrid hq 1 (z := (k+σ)*p)
      (by push_cast; exact ⟨mul_pos hin.1 (by omega),mul_lt_mul_of_pos_right hin.2 (by omega)⟩)
      (fun i _ => by fin_cases i <;> simp [duo])
      (fun i hi => by fin_cases i <;> exact absurd hi (by decide))
      (s := ((k*p : ℕ) : ℝ) + e) (by rwa [add_sub_cancel_left])
      (by
        rw [hσe]; push_cast
        rw [show (k : ℝ)*p + σ*g - (k+σ)*p = σ*(g-p) by ring,abs_mul,hab,one_mul,abs_le]
        constructor <;> linarith)
    rw [← ho] at h₃
    have hz : |((((k+σ)*p : ℤ)) : ℝ) - ((k*p : ℕ) : ℝ)| = p := by
      push_cast
      rw [show ((k : ℝ)+σ)*p - k*p = σ*p by ring,abs_mul,hab,one_mul,abs_of_nonneg (by linarith)]
    refine ⟨θ • B,by simpa using h₁.smul hθ,by simpa using h₂.smul hθ,h₃.smul,?_,?_⟩
    · have := h₅ 0
      rw [ite_eq_left (by decide),hz] at this
      rw [map_smul,smul_eq_mul]
      have : count 0 B = 2*p := by simpa [duo] using this
      rw [this]; ring
    · have := h₅ 1
      rw [ite_eq_left le_rfl,hz] at this
      have h₀ : (p : ℝ) ≠ 0 := by linarith
      have : count 1 B = 2 := by
        apply mul_left_cancel₀ h₀
        rw [mul_comm (p : ℝ) 2]
        exact this
      rw [map_smul,smul_eq_mul,this]; ring
  have hA' := hA₁.smul hφ
  rw [smul_zero] at hA'
  have hL := hB₁.add hA'
  rw [add_zero] at hL
  have hT := hnet.add hL
  rw [add_zero] at hT
  have hso : (Finsupp.single o (1 : ℝ)) o ≠ 0 := by simp
  have hr₁ := hreach.attach hnet.pos hB₁.pos (.inl hso) hB₃
  have hr₂ := hr₁.attach (hnet.add hB₁).pos hA'.pos (.inl hso) (hA₃.smul (r := φ))
  rw [add_assoc] at hr₂
  have hct := hcost.add (hB₂.add (hA₂.smul hφ))
  rw [mul_zero,add_zero,add_zero] at hct
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hgu : (h : ℝ)*g / ((![h,p*h] : Fin 2 → ℕ) 0 : ℕ) = g := mul_div_cancel_left₀ _ hH.ne'
  have hfin := Net.attain (c := h*g) (pair_grid hn hp hk hkn hh) (by positivity)
    (F := F + (B + φ • A)) (α := Finsupp.single o 1) (b := v)
    (by rw [pair_scales hh,pair_units hh,hgu]; exact hT)
    (fun u hu => by rw [(Finsupp.single_apply_ne_zero.mp hu).1,ho,pair_units hh])
    (by simp) hr₂ hct
  have m₁ : count 1 F = moves n p k g v e := family_moves hn hp hk hkn hgp hv hvb
  have m₀ : count 0 F = p * moves n p k g v e + 2 * returns p g v := by
    rw [← m₁]; exact family_steps hp hgp hv hvb
  refine Eq.mp ?_ hfin
  change Attain _ _ _ _ _ (h*v) = _
  congr 1
  funext i
  symm
  fin_cases i
  · change p*(moves n p k g v e + 2*θ) + 2*(returns p g v + φ) = count 0 (F + (B + φ • A))
    rw [map_add,map_add,map_smul,m₀,b₀,a₀,smul_eq_mul]
    ring
  · change moves n p k g v e + 2*θ = count 1 (F + (B + φ • A))
    rw [map_add,map_add,map_smul,m₁,b₁,a₁,smul_zero,add_zero]

end CoarseMoveCountTradeableVolatilitySynthesis
