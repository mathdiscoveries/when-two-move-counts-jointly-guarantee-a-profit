/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Attain
public import CoarseMoveCountTradeableVolatilitySynthesis.Shift
public import CoarseMoveCountTradeableVolatilitySynthesis.PathNet
public import CoarseMoveCountTradeableVolatilitySynthesis.Visit

/-!
# Adding a circulation

A circulation can be entered with small probability and then followed for a long time. The entry
path uses only a gap to which the circulation itself contributes, so the means remain exact. In
the limit the bound rises by at most the cost of the circulation.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c v b : ℝ} {G : Arcs L}

/-- The case of one strongly connected component in Section 4. The connector path is entered with
small probability, and the circulation is then run with a large weight. -/
theorem attach_connected (hd : IsGrid N x d) (hc : 0 ≤ c) (hv : Attain N x d c m v)
    (h : IsNet (N / d 0) (scales d) (c / d 0) G 0) (hV : ∀ e, G e ≠ 0 → Valid (scales d) e.1.1)
    (hb : CostLe G b) {e₀} (he₀ : G e₀ ≠ 0) (hcon : ∀ e, G e ≠ 0 → From G e.2) {ε : ℝ} (hε : 0 < ε) :
    Attain N x d c (fun i => m i + count i G) (v + d 0 * b + ε) := by
  let M := N / d 0
  let y := x / d 0
  let q := scales d
  let g := c / (d 0 : ℝ)
  have hn : IsGrid M y q := hd.normal
  have hq : q 0 = 1 := hd.scales_zero
  have hp : ∀ i, 0 < q i := hn.pos
  have hg : 0 ≤ g := div_nonneg hc (Nat.cast_nonneg _)
  have hD : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  -- the largest reference that changes
  obtain ⟨j,hj,hmax⟩ := (univ.filter fun i => 0 < count i G).exists_max_image id
    ⟨0,mem_filter.mpr ⟨mem_univ _,steps_pos h hq he₀⟩⟩
  have hj := (mem_filter.mp hj).2
  have hzero : ∀ i, j < i → count i G = 0 := by
    intro i hi
    by_contra hne
    have := hmax i (mem_filter.mpr ⟨mem_univ _,(count_nonneg h.pos i).lt_of_ne' hne⟩)
    exact absurd this (not_le.mpr hi)
  obtain ⟨e₁,he₁,hch⟩ := changed hj
  have hmove := move_price hq (h.move e₁ he₁)
  have hbase : ∀ i ≤ j, e₁.2.1 i = e₁.2.1 0 ∧ (q i : ℤ) ∣ e₁.2.1 0 := by
    have hdv : (q j : ℤ) ∣ e₁.2.1 0 := by
      by_contra hne
      exact hch (by rw [hmove.2 j,ite_eq_right hne])
    intro i hi
    have := dvd_trans (Int.natCast_dvd_natCast.mpr (hn.divides hi)) hdv
    exact ⟨by rw [hmove.2 i,ite_eq_left this],this⟩
  have hyM : 0 < (y : ℤ) ∧ (y : ℤ) < M := by exact_mod_cast And.intro hn.start_pos hn.start_lt
  -- the translation
  obtain ⟨τ,hτ,hin,hup,hnear⟩ : ∃ τ : ℤ, (∀ i ≤ j, (q i : ℤ) ∣ τ) ∧
      (∀ e, G e ≠ 0 → Inside M (slide j τ y e.1) ∧ Inside M (slide j τ y e.2)) ∧
      (∀ e, G e ≠ 0 → ∀ i, j < i → (q i : ℤ) ∣ e.2.1 0 + τ → e.2.1 0 + τ = y) ∧
      ∀ i, j < i → |e₁.2.1 0 + τ - y| < (q i : ℤ) := by
    have h₀ (τ : ℤ) (u : Node L) : (slide j τ y u).1 0 = u.1 0 + τ := slide_zero u
    rcases j.le_last.eq_or_lt with hl | hl
    · refine ⟨0,fun _ _ => dvd_zero _,fun e he => ?_,fun e _ i hi => ?_,fun i hi => ?_⟩
      · unfold Inside
        rw [h₀,h₀,add_zero,add_zero]
        exact ⟨(h.move e he).1,h.inside he⟩
      · exact absurd (hl ▸ hi) (not_lt.mpr i.le_last)
      · exact absurd (hl ▸ hi) (not_lt.mpr i.le_last)
    · obtain ⟨k,rfl⟩ : ∃ k : Fin L, k.castSucc = j := ⟨j.castPred hl.ne,j.castSucc_castPred hl.ne⟩
      have hk : k.castSucc < k.succ := k.castSucc_lt_succ
      let R := e₁.2.1 k.succ
      have hR : ∀ e, G e ≠ 0 → e.1.1 k.succ = R := by
        refine hcon e₁ he₁ (fun u => u.1 k.succ = R) rfl fun e he h' => ?_
        rw [← unchanged h.pos (hzero _ hk) he]
        exact h'
      have hbd : ∀ e, G e ≠ 0 → (q k.succ : ℤ) ∣ R ∧ |e.1.1 0 - R| < q k.succ ∧
          |e.2.1 0 - R| < q k.succ := by
        intro e he
        have h₁ := hV e he k.succ
        have h₂ := (hV e he).move hq (h.move e he) k.succ
        rw [← unchanged h.pos (hzero _ hk) he] at h₂
        rw [hR e he] at h₁ h₂
        exact ⟨h₁.1,h₁.2,h₂.2⟩
      have hyk : (q k.succ : ℤ) ∣ y := by exact_mod_cast hn.divides_start _
      have hMk : (q k.succ : ℤ) ∣ M := by exact_mod_cast hn.divides_end _
      have h₁ := Int.le_of_dvd hyM.1 hyk
      have h₂ := Int.le_of_dvd (sub_pos.mpr hyM.2) (dvd_sub hMk hyk)
      refine ⟨y - R,fun i hi => ?_,fun e he => ?_,fun e he i hi hdv => ?_,fun i hi => ?_⟩
      · have hi' : (q i : ℤ) ∣ q k.succ :=
          Int.natCast_dvd_natCast.mpr (hn.divides (hi.trans hk.le))
        exact dvd_trans hi' (dvd_sub hyk (hbd e₁ he₁).1)
      · unfold Inside
        rw [h₀,h₀]
        obtain ⟨_,h₃,h₄⟩ := hbd e he
        rw [abs_lt] at h₃ h₄
        omega
      · have hi' : (q k.succ : ℤ) ≤ q i := by exact_mod_cast hn.strictMono.monotone (show k.succ ≤ i from Nat.succ_le_of_lt (show (k : ℕ) < i from hi))
        have hyi : (q i : ℤ) ∣ y := by exact_mod_cast hn.divides_start _
        have h₄ := (hbd e he).2.2
        have h₅ := dvd_sub hdv hyi
        rw [abs_lt] at h₄
        have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₅ (by omega)
        omega
      · have hi' : (q k.succ : ℤ) ≤ q i := by exact_mod_cast hn.strictMono.monotone (show k.succ ≤ i from Nat.succ_le_of_lt (show (k : ℕ) < i from hi))
        have h₄ := (hbd e₁ he₁).2.2
        rw [show e₁.2.1 0 + (y - R) - y = e₁.2.1 0 - R by ring]
        exact h₄.trans_le hi'
  let G' := shift j τ y G
  let z := e₁.2.1 0 + τ
  have hG' : IsNet M q g G' 0 := h.shift hq hτ hin hup
  have h₀ : (slide j τ y e₁.2).1 0 = z := slide_zero _
  have hzin : 0 < z ∧ z < M := by have := (hin e₁ he₁).2; rwa [Inside,h₀] at this
  obtain ⟨ω,t,hω,ht,hωt,hrt,hcnt⟩ := hn.visit j hzin
    (fun i hi => dvd_add (hbase i hi).2 (hτ i hi)) hnear
  -- the entry path carries the label of the turning node
  let l : ℕ → ℝ := fun k => if k = t then e₁.2.2 + τ else ω k
  have hgood := (h.good e₁ he₁).2.1
  have hl : ∀ k, |l k - ω k| ≤ g := by
    intro k
    unfold l
    split
    next hk =>
      rw [hk,hωt]
      unfold z
      push_cast
      rw [add_sub_add_right_eq_sub]
      exact hgood
    next => simpa using hg
  have hF := track_net hq hω hn.start_pos hn.start_lt hl (ite_eq_right ht.ne')
  have hstage : stage q ω l t = slide j τ y e₁.2 := by
    unfold stage slide
    refine Prod.ext (funext fun i => ?_) (ite_eq_left rfl)
    dsimp only
    rw [hrt i]
    split
    next hi => rw [(hbase i hi).1]
    next => rfl
  obtain ⟨b₀,hb₀⟩ := CostLe.exists (track_nonneg (q := q) (ω := ω) (l := l) (settleTime M ω))
  let n₀ : Fin (L+1) → ℝ := fun i => moveCount M (q i) ω
  have entry (r : ℝ) (hr : 0 ≤ r) :
      Attain N x d c (fun i => n₀ i + r * count i G) (d 0 * (b₀ + r * b)) := by
    have hrG : IsNet M q g (r • G') 0 := by simpa using hG'.smul hr
    have hnet := hF.add hrG
    rw [add_zero] at hnet
    have := Net.attain (N := N) (x := x) (b := b₀ + r*b) hd hc hnet
      (fun u hu => by
        rw [(Finsupp.single_apply_ne_zero.mp hu).1]
        exact funext fun i => hω.1)
      (by simp)
      ((track_reach _).attach hF.pos hrG.pos (.inr ⟨_,ne_track ht,.inl hstage⟩)
        ((From.shift h.pos (hcon e₁ he₁)).smul))
      (hb₀.add ((hb.shift).smul hr))
    have he (i) : count i (track q ω l (settleTime M ω) + r • G') = n₀ i + r * count i G := by
      rw [map_add,map_smul,count_track,count_shift hzero]
      rfl
    rwa [funext he] at this
  -- a third law supplies the remaining means
  let s := 2 * |(z : ℝ) - y|
  have hs : 0 ≤ s := by positivity
  have hqj : (0 : ℝ) < q j * count j G := mul_pos (by exact_mod_cast hp j) hj
  let κ := s / (q j * count j G)
  have hκ : 0 ≤ κ := div_nonneg hs hqj.le
  have hκ' : κ * (q j * count j G) = s := div_mul_cancel₀ _ hqj.ne'
  let m₃ : Fin (L+1) → ℝ := fun i => 2 * m i - n₀ i + κ * count i G
  have hm₃ : ∀ i, 0 ≤ gap N x d m₃ i := by
    rw [hd.gap_scales,hn.gaps_iff]
    obtain ⟨h₁,h₂⟩ := hn.gaps_iff.mp ((hd.gap_scales m).mp (hv.gaps hd))
    have hm (i) : (q i : ℝ) * m₃ i = 2 * (q i * m i) - (q i * n₀ i) + κ * (q i * count i G) := by
      unfold m₃; ring
    have hc₀ (i) : (q i : ℝ) * n₀ i = (min y (M-y) : ℕ) + if i ≤ j then s else 0 := hcnt i
    constructor
    · intro i
      have hnest := mul_le_mul_of_nonneg_left (count_nested h hq hp hV (hn.dvd_succ i)) hκ
      change (q i.succ : ℝ) * m₃ i.succ ≤ q i.castSucc * m₃ i.castSucc
      rw [hm,hm,hc₀,hc₀]
      have h₁ : (q i.succ : ℝ) * m i.succ ≤ q i.castSucc * m i.castSucc := h₁ i
      by_cases hi : i.succ ≤ j
      · rw [ite_eq_left hi,ite_eq_left (i.castSucc_lt_succ.le.trans hi)]
        linarith
      · by_cases hi' : i.castSucc ≤ j
        · have he : i.castSucc = j := le_antisymm hi'
            (Nat.le_of_lt_succ (show j.val < i.val+1 from lt_of_not_ge hi))
          rw [ite_eq_right hi,ite_eq_left hi',hzero _ (lt_of_not_ge hi),he,hκ']
          rw [he] at h₁
          linarith
        · rw [ite_eq_right hi,ite_eq_right hi']
          linarith
    · rw [hm,hc₀]
      have h₂ : ((min y (M-y) : ℕ) : ℝ) ≤ q (Fin.last L) * m (Fin.last L) := h₂
      by_cases hl : Fin.last L ≤ j
      · have he : Fin.last L = j := le_antisymm hl (Fin.le_last j)
        rw [ite_eq_left hl,he,hκ']
        rw [he] at h₂
        linarith
      · rw [ite_eq_right hl,hzero _ (lt_of_not_ge hl)]
        linarith
  obtain ⟨v₃,hv₃⟩ := attain_some (c := c) hd hc hm₃
  -- choose the weight of the entry
  let K := |v₃| + |d 0 * b₀| + 1
  have hK : 0 < K := by positivity
  let η := min (1/2) (min (1/(κ+1)) (ε/K))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη₁ : η ≤ 1/2 := min_le_left _ _
  have hη₂ : η * κ ≤ 1 := by
    have : η ≤ 1/(κ+1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hη₃ : η * K ≤ ε := by
    have : η ≤ ε/K := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hK] at this
  have h₁ := (hv₃.mix hd hc (entry ((1-η*κ)/η) (div_nonneg (by linarith) hη.le))
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have h₂ := hv.mix hd hc h₁ (a := 1-2*η) (b := 2*η) (by linarith) (by linarith) (by ring)
  have he : (fun i => m i + count i G) = fun i => (1-2*η) * m i + 2*η * (1/2 * m₃ i +
      1/2 * (n₀ i + (1-η*κ)/η * count i G)) := by
    funext i
    unfold m₃
    field_simp
    ring
  rw [he]
  refine h₂.mono ?_
  have hbn := hb.nonneg
  have h₃ : η * v₃ ≤ η * |v₃| := mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
  have h₄ : η * (d 0 * b₀) ≤ η * |d 0 * b₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
  have h₅ : η * ((1-η*κ)/η * b) = (1-η*κ) * b := by field_simp
  have h₆ : 0 ≤ d 0 * (η*κ*b) := by positivity
  have h₇ : 0 ≤ η * v := mul_nonneg hη.le hv.nonneg
  unfold K at hη₃
  calc _ = (1-2*η)*v + η*v₃ + η*(d 0*b₀) + d 0 * (η * ((1-η*κ)/η * b)) := by ring
    _ ≤ _ := by rw [h₅]; linarith

/-- Adds the unreachable components of an optimizer one at a time, by induction on the number of
arcs. -/
theorem attach (hd : IsGrid N x d) (hc : 0 ≤ c) (hv : Attain N x d c m v)
    (h : IsNet (N / d 0) (scales d) (c / d 0) G 0) (hV : ∀ e, G e ≠ 0 → Valid (scales d) e.1.1)
    (hb : CostLe G b) {ε : ℝ} (hε : 0 < ε) :
    Attain N x d c (fun i => m i + count i G) (v + d 0 * b + ε) := by
  induction hk : G.support.card using Nat.strong_induction_on generalizing G b ε with
  | _ k ih =>
    by_cases hz : ∃ e, G e ≠ 0
    · obtain ⟨e₀,he₀⟩ := hz
      let C : Node L → Prop := Relation.ReflTransGen (Arc G) e₀.1
      have hC : ∀ e, G e ≠ 0 → (C e.1 ↔ C e.2) := fun e he =>
        ⟨fun hp => hp.tail he,fun hp => hp.trans (h.back (.single he))⟩
      have h₁ : IsNet (N / d 0) (scales d) (c / d 0) (G.filter fun e => C e.1) 0 := by
        have := h.filter C hC
        rwa [Finsupp.filter_zero] at this
      have h₂ : IsNet (N / d 0) (scales d) (c / d 0) (G.filter fun e => ¬ C e.1) 0 := by
        have := h.filter (fun u => ¬ C u) (fun e he => not_congr (hC e he))
        rwa [Finsupp.filter_zero] at this
      obtain ⟨b₁,b₂,hb₁,hb₂,hle⟩ := hb.split C
      have hcard : (G.filter fun e => ¬ C e.1).support.card < k := by
        rw [← hk]
        apply card_lt_card
        rw [Finsupp.support_filter]
        refine filter_ssubset.mpr ⟨e₀,Finsupp.mem_support_iff.mpr he₀,?_⟩
        exact fun hn => hn .refl
      have h₃ := ih _ hcard h₂ (fun e he => hV e (filter_ne he).2) hb₂ (half_pos hε) rfl
      have hcon : ∀ e, (G.filter fun e => C e.1) e ≠ 0 →
          From (G.filter fun e => C e.1) e.2 := by
        intro e he p hp hs e' he'
        obtain ⟨hCe,he⟩ := filter_ne he
        obtain ⟨hCe',he'⟩ := filter_ne he'
        have hpath : Relation.ReflTransGen (Arc G) e.2 e'.1 :=
          (h.back ((hC e he).mp hCe)).trans hCe'
        have aux : ∀ u, Relation.ReflTransGen (Arc G) e.2 u → C u ∧ p u := by
          intro u hu
          induction hu with
          | refl => exact ⟨(hC e he).mp hCe,hp⟩
          | tail _ hab ih => exact ⟨ih.1.tail hab,hs (_,_) (ne_filter (C := fun e => C e.1) ih.1 hab) ih.2⟩
        exact (aux _ hpath).2
      have h₄ := attach_connected hd hc h₃ h₁ (fun e he => hV e (filter_ne he).2) hb₁
        (ne_filter (C := fun e => C e.1) .refl he₀) hcon (half_pos hε)
      have he (i) : m i + count i G = m i + count i (G.filter fun e => ¬ C e.1) +
          count i (G.filter fun e => C e.1) := by
        conv_lhs => rw [← filter_split (fun e => C e.1) G,map_add]
        ring
      rw [show (fun i => m i + count i G) = _ from funext he]
      refine h₄.mono ?_
      have : (d 0 : ℝ) * (b₁+b₂) ≤ d 0 * b := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      linarith
    · push Not at hz
      have : G = 0 := Finsupp.ext hz
      subst this
      simp only [map_zero,add_zero]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (d 0)) hb.nonneg
      exact hv.mono (by linarith)

end CoarseMoveCountTradeableVolatilitySynthesis
