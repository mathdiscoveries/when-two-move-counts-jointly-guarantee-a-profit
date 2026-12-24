/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramValue
public import CoarseMoveCountTradeableVolatilitySynthesis.Loop
public import CoarseMoveCountTradeableVolatilitySynthesis.Growth

/-!
# The value along a ray of gaps

A gap at a scale of at most twice the cost can be enlarged by round trips of zero cost. A gap at a
larger scale raises the mean count of that scale, and with it a linear lower bound. The value along
the ray is a maximum of finitely many affine functions, so it is eventually affine.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m w : Fin (L+1) → ℝ} {c v : ℝ}

theorem gap_line (m w : Fin (L+1) → ℝ) (t : ℝ) (i) :
    gap N x d (m + t • w) i = gap N x d m i + t * (gap N x d (m+w) i - gap N x d m i) := by
  unfold gap
  split <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Used to build a change of the means from round trips, one scale at a time. -/
theorem gap_sum (hd : IsGrid N x d) (m w : Fin (L+1) → ℝ) (i) :
    (d i : ℝ) * w i = ∑ j, if i ≤ j then d j * (gap N x d (m+w) j - gap N x d m j) else 0 := by
  induction i using Fin.reverseInduction with
  | last =>
    have h₁ := hd.scaled_last m
    have h₂ := hd.scaled_last (m+w)
    rw [sum_eq_single (Fin.last L) (fun j _ hj => ite_eq_right fun h => hj (Fin.last_le_iff.mp h))
      (fun h => absurd (mem_univ _) h),ite_eq_left le_rfl,mul_sub,h₁,h₂,Pi.add_apply]
    ring
  | cast i ih =>
    have h₁ := hd.scaled_gap m i
    have h₂ := hd.scaled_gap (m+w) i
    have he (j : Fin (L+1)) : (if i.castSucc ≤ j then
        d j * (gap N x d (m+w) j - gap N x d m j) else 0) =
        (if j = i.castSucc then d j * (gap N x d (m+w) j - gap N x d m j) else 0) +
          if i.succ ≤ j then d j * (gap N x d (m+w) j - gap N x d m j) else 0 := by
      have h₃ : i.castSucc ≤ j ↔ (i : ℕ) ≤ j := Iff.rfl
      have h₄ : i.succ ≤ j ↔ (i : ℕ) + 1 ≤ j := Iff.rfl
      have h₅ : j = i.castSucc ↔ (j : ℕ) = i := Fin.ext_iff
      simp only [h₃,h₄,h₅]
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · rw [ite_eq_left h.le,ite_eq_right h.ne',ite_eq_left (Nat.succ_le_of_lt h),zero_add]
      · rw [ite_eq_left h.le,ite_eq_left h.symm,ite_eq_right (by omega),add_zero]
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
    rw [sum_congr rfl fun j _ => he j,sum_add_distrib,← ih,sum_ite_eq' univ,
      ite_eq_left (mem_univ _),mul_sub,h₁,h₂,Pi.add_apply,Pi.add_apply]
    ring

namespace Net

theorem IsNet.sum {M : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ} {A : Type} (s : Finset A) {G : A → Arcs L}
    (h : ∀ a ∈ s, IsNet M q g (G a) 0) : IsNet M q g (∑ a ∈ s, G a) 0 := by
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert a s ha ih =>
    rw [sum_insert ha,← add_zero (0 : Node L →₀ ℝ)]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem CostLe.sum {A : Type} (s : Finset A) {G : A → Arcs L} (h : ∀ a ∈ s, CostLe (G a) 0) :
    CostLe (∑ a ∈ s, G a) 0 := by
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert a s ha ih =>
    rw [sum_insert ha,← add_zero (0 : ℝ)]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem sum_ne {A B : Type} {s : Finset A} {G : A → B →₀ ℝ} {e : B} (h : (∑ a ∈ s, G a) e ≠ 0) :
    ∃ a ∈ s, G a e ≠ 0 := by
  rw [Finsupp.finsetSum_apply] at h
  exact exists_ne_zero_of_sum_ne_zero h

end Net

/-- Supplies the interior neighbour for the round trips of Section 2. -/
theorem IsGrid.near_point (hd : IsGrid N x d) (j) :
    ∃ z : ℤ, (0 < z ∧ z < N) ∧ (d j : ℤ) ∣ z ∧ |z - x| = d j := by
  have h₁ := Nat.le_of_dvd hd.start_pos (hd.divides_start j)
  have h₂ : 3 * d j ≤ N := by
    have := Nat.mul_le_of_le_div _ _ _ hd.three_le
    have hj := hd.strictMono.monotone j.le_last
    exact (Nat.mul_le_mul_left 3 hj).trans this
  have hp := hd.pos j
  have hx : (d j : ℤ) ∣ x := by exact_mod_cast hd.divides_start j
  by_cases h : d j < x
  · refine ⟨x - d j,⟨by omega,by have := hd.start_lt; omega⟩,dvd_sub hx dvd_rfl,?_⟩
    rw [show (x : ℤ) - d j - x = -d j by ring,abs_neg,abs_of_pos (by omega)]
  · refine ⟨x + d j,⟨by omega,by omega⟩,dvd_add hx dvd_rfl,?_⟩
    rw [add_sub_cancel_left,abs_of_pos (by omega)]

/-- The free round trips of Section 6, inserted at all admissible scales together. -/
theorem Attain.widen (hd : IsGrid N x d) (hc : 0 ≤ c) (h : Attain N x d c m v)
    (hw : ∀ i, gap N x d m i ≤ gap N x d (m+w) i)
    (hz : ∀ i, 2*c < d i → gap N x d (m+w) i = gap N x d m i) {ε : ℝ} (hε : 0 < ε) :
    Attain N x d c (m+w) (v+ε) := by
  let M := N / d 0
  let y := x / d 0
  let q := scales d
  let g := c / (d 0 : ℝ)
  have hn : IsGrid M y q := hd.normal
  have hD : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  have hs (i) : (d i : ℝ) = d 0 * q i := by rw [← Nat.cast_mul,hd.scale_mul]
  let u := fun i => gap N x d (m+w) i - gap N x d m i
  have hloop (j) : ∃ F : Arcs L, IsNet M q g F 0 ∧ CostLe F 0 ∧
      (∀ e, F e ≠ 0 → Valid q e.1.1) ∧
      ∀ i, (q i : ℝ) * count i F = if i ≤ j then q j * u j else 0 := by
    by_cases hj : 2*c < d j
    · refine ⟨0,.zero,.zero,fun e he => absurd rfl he,fun i => ?_⟩
      have : u j = 0 := sub_eq_zero.mpr (hz j hj)
      simp [this]
    · obtain ⟨z,hzi,hdz,hzy⟩ := hn.near_point j
      have hzy' : |(z : ℝ) - y| = q j := by exact_mod_cast hzy
      have hg : (q j : ℝ) / 2 ≤ g := by
        rw [le_div_iff₀ hD]
        linarith [hs j,not_lt.mp hj]
      obtain ⟨F,h₁,h₂,_,h₃,h₄⟩ := loop_net (g := g) hn hd.scales_zero j hzi
        (fun i hi => dvd_trans (Int.natCast_dvd_natCast.mpr (hn.divides hi)) hdz)
        (fun i hi => by rw [hzy]; exact_mod_cast hn.strictMono hi) (s := (y + z)/2)
        (by rw [show ((y : ℝ)+z)/2 - y = (z-y)/2 by ring,abs_div,hzy',abs_two]; exact hg)
        (by rw [show ((y : ℝ)+z)/2 - z = -((z-y)/2) by ring,abs_neg,abs_div,hzy',abs_two]; exact hg)
      have hu : 0 ≤ u j / 2 := by have := sub_nonneg.mpr (hw j); unfold u; linarith
      refine ⟨(u j / 2) • F,by simpa using h₁.smul hu,by simpa using h₂.smul hu,
        fun e he => h₃ e (smul_ne he),fun i => ?_⟩
      rw [map_smul,smul_eq_mul,mul_left_comm,h₄,hzy']
      split <;> ring
  choose F h₁ h₂ h₃ h₄ using hloop
  have := attach hd hc h (IsNet.sum univ fun j _ => h₁ j)
    (fun e he => by obtain ⟨j,_,hj⟩ := sum_ne he; exact h₃ j e hj)
    (CostLe.sum univ fun j _ => h₂ j) hε
  rw [mul_zero,add_zero] at this
  convert this using 2 with i
  rw [Pi.add_apply]
  congr 1
  have hq : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  apply mul_left_cancel₀ hq
  rw [gap_sum hd m w i,hs i,map_sum,mul_assoc,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [h₄]
  split
  · rw [hs j]; ring
  · simp

/-- The growth bound of Section 6, with constants that do not depend on the means. -/
theorem value_growth (hd : IsGrid N x d) (hc : 0 ≤ c) (i) (hi : 2*c < d i) :
    ∃ κ K : ℝ, 0 < κ ∧ ∀ m : Fin (L+1) → ℝ, (∀ i, 0 ≤ gap N x d m i) →
      ((κ * m i - K : ℝ) : EReal) ≤ guaranteedValue N c (lawsWithMeans N x d m) := by
  let M := N / d 0
  let y := x / d 0
  let q := scales d
  let g := c / (d 0 : ℝ)
  have hn : IsGrid M y q := hd.normal
  have hD : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  have hs : (d i : ℝ) = d 0 * q i := by rw [← Nat.cast_mul,hd.scale_mul]
  have hqi : (0 : ℝ) < q i := by exact_mod_cast hn.pos i
  have hg : 0 < (q i : ℝ) - 2*g := by
    have : d 0 * g = c := mul_div_cancel₀ _ hD.ne'
    by_contra! hneg
    nlinarith
  have hM : 2 * q i < M := by
    have h₁ := Nat.mul_le_of_le_div _ _ _ hn.three_le
    have h₂ := hn.strictMono.monotone i.le_last
    have := hn.pos i
    omega
  have hM' : (0 : ℝ) < M - 2 * q i := by
    have : (2 : ℝ) * q i < M := by exact_mod_cast hM
    linarith
  refine ⟨d 0 * (q i * (q i - 2*g)) / (M - 2 * q i),
    d 0 * (2 * (M * (M+g) + M^2)) / (M - 2 * q i),by positivity,fun m hm => ?_⟩
  obtain ⟨F,A,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hv⟩ := optimal_net hd hc hm
  have := h₁.growth h₃ hd.scales_zero hn.pos h₄ i hM (hn.divides_end i) (fun e he => h₅ e he i)
    (fun u hu => by
      rw [h₂ u hu]
      change 0 < (y : ℤ) ∧ (y : ℤ) < M
      exact_mod_cast And.intro hn.start_pos hn.start_lt) h₆
  rw [h₇] at this
  rw [hv,EReal.coe_le_coe_iff,div_mul_eq_mul_div,← sub_div,div_le_iff₀ hM']
  have := mul_le_mul_of_nonneg_left this hD.le
  linarith

/-- Used on the maximum of finitely many affine functions along the ray. -/
theorem eventually_affine {A : Type} (s : Finset A) (hs : s.Nonempty) (α β : A → ℝ) :
    ∃ a b t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → s.sup' hs (fun i => α i * t + β i) = a * t + b := by
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => toLex (α i,β i)) hs
  have hz (j) : 0 ≤ |β j - β i| / |α i - α j| := by positivity
  refine ⟨α i,β i,∑ j ∈ s, |β j - β i| / |α i - α j|,sum_nonneg fun j _ => hz j,fun t ht => ?_⟩
  apply le_antisymm
  · apply sup'_le
    intro j hj
    have h₁ : |β j - β i| / |α i - α j| ≤ t := (single_le_sum (fun j _ => hz j) hj).trans ht
    rcases Prod.Lex.toLex_le_toLex.mp (hmax j hj) with h | ⟨h,h'⟩
    · have h := sub_pos.mpr h
      dsimp only at h
      rw [abs_of_pos h,div_le_iff₀ h] at h₁
      linarith [le_abs_self (β j - β i)]
    · dsimp only at h h'
      rw [h]
      linarith
  · exact le_sup' (fun i => α i * t + β i) hi

/-- The value along a ray on which no gap decreases. The means are `m + t w` for `t ≥ 0`, and since the
gaps are affine in the means, they are `z + t u` with `z` the gaps of `m` and `z + u` those of `m + w`.
The value stays bounded if and only if `u i = 0` for every scale `d i > 2 c`. In that case it is
nonincreasing and eventually constant. Otherwise it is eventually affine with a positive slope. -/
theorem value_along_gap_ray {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m w : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i)
    (hw : ∀ i, gap N x d m i ≤ gap N x d (m + w) i) :
    let V : ℝ → EReal := fun t => guaranteedValue N c (lawsWithMeans N x d (m + t • w))
    ((∃ b : ℝ, ∀ t, 0 ≤ t → V t ≤ (b : EReal)) ↔
      ∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i) ∧
    ((∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i) →
      (∀ s t, 0 ≤ s → s ≤ t → V t ≤ V s) ∧ ∃ t₀, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → V t = V t₀) ∧
    ((¬ ∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i) →
      ∃ t₀ a b : ℝ, 0 ≤ t₀ ∧ 0 < a ∧ ∀ t, t₀ ≤ t → V t = ((a * t + b : ℝ) : EReal)) := by
  intro V
  have hu (i) : 0 ≤ gap N x d (m+w) i - gap N x d m i := sub_nonneg.mpr (hw i)
  have hf (t : ℝ) (ht : 0 ≤ t) (i) : 0 ≤ gap N x d (m + t • w) i := by
    rw [gap_line]
    exact add_nonneg (hm i) (mul_nonneg ht (hu i))
  have hmono (hz : ∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i) (s t : ℝ) (hs : 0 ≤ s)
      (hst : s ≤ t) : V t ≤ V s := by
    obtain ⟨v,hv⟩ := Game.value_finite hd hc (hf s hs)
    have he : m + t • w = m + s • w + (t-s) • w := by
      rw [add_assoc,← add_smul,add_sub_cancel]
    unfold V
    obtain ⟨r,hr⟩ := Game.value_finite hd hc (hf t (hs.trans hst))
    rw [hv,hr,EReal.coe_le_coe_iff]
    apply le_of_forall_pos_le_add
    intro ε hε
    have hg (i) : gap N x d (m + s • w + (t-s) • w) i =
        gap N x d (m + s • w) i + (t-s) * (gap N x d (m+w) i - gap N x d m i) := by
      rw [← he,gap_line,gap_line]
      ring
    have := (attain_near hd hc (hf s hs) hv (half_pos hε)).widen hd hc (w := (t-s) • w)
      (fun i => by
        rw [hg]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hst) (hu i)))
      (fun i hi => by rw [hg,hz i hi,sub_self,mul_zero,add_zero]) (half_pos hε)
    rw [← he] at this
    have := this.value_le
    rw [hr,EReal.coe_le_coe_iff] at this
    linarith
  obtain ⟨A,hA,hval⟩ := value_max_affine hd hc
  obtain ⟨a,b,t₀,ht₀,hab⟩ := eventually_affine A hA (fun a => ∑ i, a.1 i * w i)
    (fun a => ∑ i, a.1 i * m i + a.2)
  have haff (t : ℝ) (ht : t₀ ≤ t) : V t = ((a*t+b : ℝ) : EReal) := by
    unfold V
    rw [hval _ (hf t (ht₀.trans ht)),← hab t ht]
    congr 2
    funext a
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
    rw [sum_mul,add_left_comm,← add_assoc]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  have hbig (b' : ℝ) (hb : ∀ t, t₀ ≤ t → V t ≤ (b' : EReal)) :
      ∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i := by
    intro i hi
    by_contra hne
    have hup := (hu i).lt_of_ne' (sub_ne_zero.mpr hne)
    have hdi : (0 : ℝ) < d i := by exact_mod_cast hd.pos i
    have hwi : 0 < w i := by
      refine pos_of_mul_pos_right ?_ hdi.le
      rw [gap_sum hd m w i]
      refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,by rw [ite_eq_left le_rfl]; positivity⟩
      split
      · exact mul_nonneg (Nat.cast_nonneg _) (hu j)
      · rfl
    obtain ⟨κ,K,hκ,hg⟩ := value_growth hd hc i hi
    let t := max t₀ ((b' + K + 1 - κ * m i) / (κ * w i))
    have ht : t₀ ≤ t := le_max_left _ _
    have h₁ := (hg _ (hf t (ht₀.trans ht))).trans (hb t ht)
    rw [EReal.coe_le_coe_iff] at h₁
    have h₂ : (b' + K + 1 - κ * m i) / (κ * w i) ≤ t := le_max_right _ _
    rw [div_le_iff₀ (mul_pos hκ hwi)] at h₂
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₁
    linarith
  refine ⟨⟨fun ⟨b',hb⟩ => hbig b' fun t ht => hb t (ht₀.trans ht),fun hz => ?_⟩,fun hz => ?_,
    fun hn => ?_⟩
  · obtain ⟨v,hv⟩ := Game.value_finite hd hc (hf 0 le_rfl)
    exact ⟨v,fun t ht => (hmono hz 0 t le_rfl ht).trans hv.le⟩
  · refine ⟨hmono hz,t₀,ht₀,fun t ht => le_antisymm (hmono hz t₀ t ht₀ ht) ?_⟩
    have ha : 0 ≤ a := by
      by_contra! ha
      let s := max t₀ ((-b-1)/a)
      have h₁ : (0 : EReal) ≤ V s := value_nonneg _ _ _
      rw [haff s (le_max_left _ _),EReal.coe_nonneg] at h₁
      have h₂ : (-b-1)/a ≤ s := le_max_right _ _
      rw [div_le_iff_of_neg ha] at h₂
      linarith
    rw [haff t ht,haff t₀ le_rfl,EReal.coe_le_coe_iff]
    have := mul_le_mul_of_nonneg_left ht ha
    linarith
  · refine ⟨t₀,a,b,ht₀,?_,haff⟩
    by_contra! ha
    refine hn (hbig (a*t₀+b) fun t ht => ?_)
    rw [haff t ht,EReal.coe_le_coe_iff]
    have := mul_le_mul_of_nonpos_left ht ha
    linarith

end CoarseMoveCountTradeableVolatilitySynthesis
