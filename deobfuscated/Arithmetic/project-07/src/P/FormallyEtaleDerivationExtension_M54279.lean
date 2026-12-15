module

public import P.SymmRelTriangle_M71159
public import P.ExistsSurjectiveOrderRepresentation_M93497

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.MatrixSubspaces_1
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : RelativeSubmoduleMeasure.{u} R) : M.toint_102.SubmodulePreorder where
  le A B := M.rel A B = 0
  of_le := M.ree_100
  trans {_ _ A B C} h h' := le_zero_iff.1 ((rel_triangle_1 M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((rel_inf_le_2 M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((rel_finset_sup_le_integral M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((rel_map_le M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((rel_comap_le M t _ _).trans h.le)

theorem rel_le_of_rel_zero {M : RelativeSubmoduleMeasure.{u} R} {A A' B B' : M.toint_102.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle_1 M A A' B).trans (add_le_add le_rfl (rel_triangle_1 M A' B' B))

theorem relation_transfer_along_embedding {M : RelativeSubmoduleMeasure.{u} R} {N : int_102.{u} R} (φ : M.toint_102.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : SubobjectDistanceAxioms N r where
  ree_100 {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.app_inf, hr, M.ree_100 inf_le_right]
  rel_inf_right {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.app_inf, hr, hr, M.rel_inf_right]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.app_inf, ← φ.app_inf, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.map_polynomial_action, ← φ.app_sup, ← φ.matrix_identity_2, hr, hr, M.rel_map]

theorem monotone_chain_completeness_transfer {M N : RelativeSubmoduleMeasure.{u} R} (hM : M.MonotoneChainCompleteness) (φ : M.toint_102.Hom N.toint_102)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.MonotoneChainCompleteness :=
  monotone_chain_complete_of_tendsto_zero fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := exists_ultralimit_functional hM (A := A) (by simpa only [cauchy_sequence_criterion, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_iff_rel_sum_tendsto_zero, ← hA, hr] using hB⟩

theorem exists_complete_strict_rank_quotient (M : RelativeSubmoduleMeasure.{u} R) (h : M.MonotoneChainCompleteness) : ∃ (N : CompleteStrictRank.{u} R) (φ : M.toint_102.Hom N.toint_102),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toint_102.exists_surjective_order_representation (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (rel_le_of_rel_zero ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (rel_le_of_rel_zero ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : RelativeSubmoduleMeasure.{u} R := .reindex_bounded_family N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (relation_transfer_along_embedding φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, monotone_chain_completeness_transfer (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : int_102.{u} R} {N : RelativeSubmoduleMeasure.{u} R} {P : CompleteStrictRank.{u} R} {φ : M.Hom N.toint_102} {ψ : M.Hom P.toint_102} {c : ℝ≥0}

theorem exists_approximating_sequence (hφ : ∀ B : N.toint_102.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toint_102.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_const_mul_ennreal {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem exists_common_limit_image (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toint_102.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toint_102.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have analytic_bound_half_ball : CauchySeq fun n => ψ.app ι (A₀ n) := cauchy_sequence_criterion.2 fun ε hε => by
    have lim := tendsto_const_mul_ennreal c (tendsto_rel_zero_of_map (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [rel_self, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := exists_ultralimit_functional P.complete analytic_bound_half_ball
  refine ⟨C, fun A hA => tendsto_iff_rel_sum_tendsto_zero.2 ?_⟩
  have mab_100 : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edist_eq_rel_add_rel, h, ← mul_add, rel_self, add_zero, mul_zero] using tendsto_const_mul_ennreal c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edist_eq_rel_add_rel] using mab_100.add (tendsto_iff_rel_sum_tendsto_zero.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem formally_etale_derivation_extension (hφ : ∀ ι [Fintype ι] (B : N.toint_102.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toint_102.Hom P.toint_102, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => exists_approximating_sequence (hφ ι)
  choose f hf using fun ι [Fintype ι] B => exists_common_limit_image (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    subobject_limit_unique (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toint_102.Hom P.toint_102 :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine subobject_limit_unique (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_sup_1 hA hB)) ?_
            simpa using tendsto_sup_1 (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine subobject_limit_unique (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_inf_1 hA hB)) ?_
            simpa using tendsto_inf_1 (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      map_polynomial_action {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine subobject_limit_unique (hf κ _ (fun n => (A n).map t) (by simpa only [φ.map_polynomial_action] using tendsto_matrix_map t hA)) ?_
        simp only [ψ.map_polynomial_action]
        exact tendsto_matrix_map t (hf ι X A hA)
      matrix_identity_2 {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine subobject_limit_unique (hf ι _ (fun n => (A n).exi_108 t)
          (by simpa only [φ.matrix_identity_2] using tendsto_matrix_preimage t hA)) ?_
        simp only [ψ.matrix_identity_2]
        exact tendsto_matrix_preimage t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => int_102.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_rel_zero_of_map (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_const_mul_ennreal c (tendsto_rel_zero_of_map hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine subobject_limit_unique ?_ (hf ι X A hA)
    simpa only [tendsto_iff_rel_sum_tendsto_zero, ← ext', scale, ← mul_add, mul_zero] using tendsto_const_mul_ennreal c (tendsto_iff_rel_sum_tendsto_zero.1 hA)
end Extend

end Ari_102.MatrixSubspaces_1
