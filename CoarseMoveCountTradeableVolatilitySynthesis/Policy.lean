/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Dual

/-!
# Removing the hidden price label

If keeping the incoming inventory fails, a violating successor label must be
outside the band. A violation above the ask forces the ask action to be a
purchase, so its dual inequality pays the actual transaction cost on every
successor. The bid case is symmetric.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open scoped Classical
noncomputable section
variable {L M y : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ}
variable {l : Data L →ₗ[ℝ] ℝ} {v w : Fin (L+1) → ℤ}

/-- Lower envelope over the available shadow labels. -/
def reserve (M : ℕ) (g : ℝ) (l : Data L →ₗ[ℝ] ℝ) (v : Fin (L+1) → ℤ) (a : ℝ) :=
  if h : (labels M g v).Nonempty then (labels M g v).inf' h (fun s => pot l (v,s) + s*a)
  else 0

theorem reserve_le {s : ℝ} (hs : s ∈ labels M g v) (l : Data L →ₗ[ℝ] ℝ) (a : ℝ) :
    reserve M g l v a ≤ pot l (v,s) + s*a := by
  rw [reserve,dite_eq_left (show (labels M g v).Nonempty from ⟨s,hs⟩)]
  exact inf'_le (fun t => pot l (v,t) + t*a) hs

theorem endpoints (hg : 0 ≤ g) (hv : 0 < v 0 ∧ v 0 < M) :
    (v 0 : ℝ)-g ∈ labels M g v ∧ (v 0 : ℝ)+g ∈ labels M g v := by
  have hn : (v 0).toNat ∈ Ioo 0 M := mem_Ioo.mpr ⟨by omega,by omega⟩
  have he : ((v 0).toNat : ℝ) = v 0 := by exact_mod_cast Int.toNat_of_nonneg hv.1.le
  rw [labels,ite_eq_left hv]
  constructor
  · exact mem_filter.mpr ⟨mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_image.mpr ⟨_,hn,by rw [he]⟩)))),le_rfl,by linarith⟩
  · exact mem_filter.mpr ⟨mem_union.mpr (.inr (mem_image.mpr ⟨_,hn,by rw [he]⟩)),
      by linarith,le_rfl⟩

theorem labels_nonempty (hg : 0 ≤ g) (v : Fin (L+1) → ℤ) : (labels M g v).Nonempty := by
  by_cases hv : 0 < v 0 ∧ v 0 < M
  · exact ⟨_,(endpoints hg hv).1⟩
  · simp [labels,hv]

theorem label_list {s : ℝ} (hv : v ∈ vertices M y q) (hs : s ∈ labels M g v) :
    s ∈ priceList M g := by
  unfold labels at hs
  split at hs
  · exact (mem_filter.mp hs).1
  · rename_i hn
    have hb := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 0)
    rw [mem_singleton.mp hs]
    have he : v 0 = 0 ∨ v 0 = M := by omega
    rcases he with he | he <;> simp [he,priceList]

theorem copy_mem (hv : v ∈ vertices M y q) {s} (hs : s ∈ labels M g v) :
    (v,s) ∈ copies M y q g :=
  mem_biUnion.mpr ⟨_,hv,mem_image.mpr ⟨_,hs,rfl⟩⟩

theorem Support.opening (h : Support M y q g l) (hg : 0 ≤ g)
    (hv : v ∈ vertices M y q) (ho : v = fun _ => (y : ℤ)) :
    -l (rhs 0) ≤ reserve M g l v 0 := by
  rw [reserve,dite_eq_left (labels_nonempty hg v)]
  exact le_inf' _ _ fun s hs => by simpa using h.start (copy_mem hv hs) ho

theorem Support.closing (h : Support M y q g l) (hv : ¬ (0 < v 0 ∧ v 0 < (M : ℤ)))
    (a : ℝ) : reserve M g l v a = v 0 * a := by
  simp [reserve,labels,hv,h.terminal (v,v 0) hv]

/-- The one-step inequality required of a new observable position b. -/
def Pays (M y : ℕ) (q : Fin (L+1) → ℕ) (g : ℝ) (l : Data L →ₗ[ℝ] ℝ)
    (v : Fin (L+1) → ℤ) (a b : ℝ) : Prop :=
  ∀ w ∈ vertices M y q, IsMove M q v w → ∀ t ∈ labels M g w,
    reserve M g l v a + charge l v w + (v 0 * (b-a) + g * |b-a|) ≤ pot l (w,t) + t*b

theorem Support.action (h : Support M y q g l) (hg : 0 ≤ g)
    (hv : v ∈ vertices M y q) {a : ℝ} (ha : |a| ≤ l (costDir L)) :
    ∃ b, |b| ≤ l (costDir L) ∧ Pays M y q g l v a b := by
  by_cases hp : Pays M y q g l v a a
  · exact ⟨a,ha,hp⟩
  unfold Pays at hp
  push Not at hp
  obtain ⟨w,hw,hm,t,ht,hn⟩ := hp
  simp only [sub_self,mul_zero,abs_zero,add_zero] at hn
  let b := fun s => l (driftDir (v,s))
  have he (s) (hs : s ∈ labels M g v) (z) (hz : z ∈ vertices M y q)
      (hm' : IsMove M q v z) (u) (hu : u ∈ labels M g z) :
      reserve M g l v a + charge l v z + s * (b s-a) ≤ pot l (z,u) + u * b s := by
    have hx := h.edge (u := (v,s)) (v := (z,u))
      (mem_filter.mpr ⟨mem_product.mpr ⟨copy_mem hv hs,copy_mem hz hu⟩,hm'⟩)
    dsimp only at hx
    unfold b
    linarith only [hx,reserve_le hs l a]
  have hout : t < (v 0 : ℝ)-g ∨ (v 0 : ℝ)+g < t := by
    by_contra! ht'
    have hs : t ∈ labels M g v := by
      rw [labels,ite_eq_left hm.1]
      exact mem_filter.mpr ⟨label_list hw ht,ht'⟩
    linarith only [hn,he t hs w hw hm t ht]
  obtain ⟨hs,hb⟩ := endpoints hg hm.1
  rcases hout with hl | hl
  · let s := (v 0 : ℝ)-g
    have hle : b s ≤ a := by
      by_contra! hx
      have := mul_nonneg (sub_nonneg.mpr (show t ≤ s from hl.le)) (sub_nonneg.mpr hx.le)
      linarith only [this,hn,he s hs w hw hm t ht]
    refine ⟨b s,h.drift _,?_⟩
    intro z hz hz' u hu
    rw [abs_of_nonpos (sub_nonpos.mpr hle),mul_neg,← sub_eq_add_neg,← sub_mul]
    exact he s hs z hz hz' u hu
  · let s := (v 0 : ℝ)+g
    have hle : a ≤ b s := by
      by_contra! hx
      have := mul_nonneg (sub_nonneg.mpr (show s ≤ t from hl.le)) (sub_nonneg.mpr hx.le)
      linarith only [this,hn,he s hb w hw hm t ht]
    refine ⟨b s,h.drift _,?_⟩
    intro z hz hz' u hu
    rw [abs_of_nonneg (sub_nonneg.mpr hle),← add_mul]
    exact he s hb z hz hz' u hu

end
end LP

end CoarseMoveCountTradeableVolatilitySynthesis

