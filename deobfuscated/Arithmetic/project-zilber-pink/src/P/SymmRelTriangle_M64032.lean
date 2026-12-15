module

public import P.SquareCornerBounds_M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace ContinuousMatrixMaps_1
variable {R : Type} [CommRing R] {M : CompleteStrictRank.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem symm_rel_triangle (A B C : M.toint_102.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.rel_triangle_1 _ _ _) (M.rel_triangle_1 _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem eq_of_rel_add_rel_eq_zero {A B : M.toint_102.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance h_arg_3142 : EMetricSpace (M.toint_102.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.ree_100 le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := symm_rel_triangle
  eq_of_edist_eq_zero := eq_of_rel_add_rel_eq_zero

theorem edist_eq_rel_add_rel (A B : M.toint_102.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem rel_le_edist (A B : M.toint_102.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem rel_le_edist_swap (A B : M.toint_102.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_rel_sum_tendsto_zero {α : Type*} {l : Filter α} {A : α → M.toint_102.Sub ι} {B : M.toint_102.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem continuous_rel : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub ι => M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q => ?_
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.rel_triangle_1 _ q.1 _).trans (by gcongr; exact M.rel_triangle_1 _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(rel_le_edist _ _).trans h1, (rel_le_edist_swap _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem continuous_of_relative_contraction {f : M.toint_102.Sub ι → M.toint_102.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

theorem continuous_of_rel_le {μ : Type} [Fintype μ]
    {f : M.toint_102.Sub ι → M.toint_102.Sub κ → M.toint_102.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub κ => f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q => ?_).continuous
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, edist_eq_rel_add_rel]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem continuous_matrix_map (t : Matrix κ ι R) : Continuous (int_102.Sub.map (M := M.toint_102) t) :=
  continuous_of_relative_contraction fun A B => M.rel_map_le t A B

theorem continuous_matrix_preimage (t : Matrix κ ι R) : Continuous (int_102.Sub.exi_108 (M := M.toint_102) t) :=
  continuous_of_relative_contraction fun A B => M.rel_comap_le t A B

theorem continuous_submodule_inf : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub ι => p.1 ⊓ p.2 :=
  continuous_of_rel_le (f := fun A B => A ⊓ B) fun _ _ _ _ => M.relation_inf_le_add _ _ _ _

theorem continuous_sup_1 : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub ι => p.1 ⊔ p.2 :=
  continuous_of_rel_le (f := fun A B => A ⊔ B) fun _ _ _ _ => M.rel_sup_le_add _ _ _ _

theorem continuous_sum_submodule : Continuous fun p : M.toint_102.Sub ι × M.toint_102.Sub κ => p.1.sum_index_submodule p.2 :=
  continuous_of_rel_le (f := fun A B => A.sum_index_submodule B) fun _ _ _ _ => (M.relative_sum_index _ _ _ _).le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toint_102.Sub ι} {S S' : M.toint_102.Sub ι}
  {B : α → M.toint_102.Sub κ} {T : M.toint_102.Sub κ}

theorem tendsto_rel_zero_of_map (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_matrix_map (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_matrix_map t).tendsto S).comp h

theorem tendsto_matrix_preimage (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).exi_108 t) l (𝓝 (T.exi_108 t)) :=
  ((continuous_matrix_preimage t).tendsto T).comp h

theorem tendsto_inf_1 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (continuous_submodule_inf.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendsto_sum_index_submodule (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).sum_index_submodule (B x)) l (𝓝 (S.sum_index_submodule T)) :=
  by
    have hc := ((continuous_sum_submodule (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem is_closed_submodule_le : IsClosed {p : M.toint_102.Sub ι × M.toint_102.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.toint_102.Sub ι × M.toint_102.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p => ⟨M.ree_100, M.strict⟩
  simp_rw [h]
  exact isClosed_eq continuous_rel continuous_const

private theorem exists_limit_of_cauchy {u : ℕ → M.toint_102.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.exists_ultralimit_functional u fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn => (rel_le_edist _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, tendsto_iff_rel_sum_tendsto_zero.2 hE⟩

theorem exists_limit_of_summable_edist (u : ℕ → M.toint_102.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) :=
  exists_limit_of_cauchy (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h)

scoped instance complete_space_of_chain_completeness : CompleteSpace (M.toint_102.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu => exists_limit_of_cauchy hu
end ContinuousMatrixMaps_1

end Ari_102
