module

public import P.FormallyEtaleDerivationExtension_M54279

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.MatrixSubspaces_1
universe u
open int_102

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def exists_pointwise_ultrafilter_limit (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_ultrafilter_of_bounded_1 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (exists_pointwise_ultrafilter_limit 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem ultrafilter_limit_const (c : ℝ≥0∞) : exists_pointwise_ultrafilter_limit 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_ultrafilter_of_bounded_1 𝒰 _) tendsto_const_nhds

theorem ultrafilter_limit_add (a b : I → ℝ≥0∞) : exists_pointwise_ultrafilter_limit 𝒰 (fun i => a i + b i) = exists_pointwise_ultrafilter_limit 𝒰 a + exists_pointwise_ultrafilter_limit 𝒰 b :=
  tendsto_nhds_unique (tendsto_ultrafilter_of_bounded_1 𝒰 _) ((tendsto_ultrafilter_of_bounded_1 𝒰 a).add (tendsto_ultrafilter_of_bounded_1 𝒰 b))

variable (M : I → RelativeSubmoduleMeasure.{u} R)

def product_subspace_measure {ι : Type} [Fintype ι] (X Y : (int_102.wei_100 fun i => (M i).toint_102).Sub ι) : ℝ≥0∞ :=
  exists_pointwise_ultrafilter_limit 𝒰 fun i => (M i).rel (weighted_product_component X i) (weighted_product_component Y i)

theorem rel_ultralimit (S T : ∀ i, (M i).toint_102.Sub ι) :
    product_subspace_measure 𝒰 M (product_subobject_1 S) (product_subobject_1 T) = exists_pointwise_ultrafilter_limit 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [product_subspace_measure, components_of_assembled_submodule, components_of_assembled_submodule]

theorem coordinate_submodule_relative_measure : SubobjectDistanceAxioms (int_102.wei_100 fun i => (M i).toint_102) (product_subspace_measure 𝒰 M) where
  ree_100 {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := product_submodule_bijective.2 X
    obtain ⟨T, rfl⟩ := product_submodule_bijective.2 Y
    simp only [rel_ultralimit, fun i => (M i).ree_100 (product_subobject_le_iff.1 h i), ultrafilter_limit_const]
  rel_inf_right X Y := by
    obtain ⟨S, rfl⟩ := product_submodule_bijective.2 X
    obtain ⟨T, rfl⟩ := product_submodule_bijective.2 Y
    simp only [← product_subobject_inf_1, rel_ultralimit, Pi.inf_apply, RelativeSubmoduleMeasure.rel_inf_right]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := product_submodule_bijective.2 X
    obtain ⟨T, rfl⟩ := product_submodule_bijective.2 Y
    obtain ⟨U, rfl⟩ := product_submodule_bijective.2 Z
    simp only [rel_ultralimit, fun i => (M i).rel_add (product_subobject_le_iff.1 h i) (product_subobject_le_iff.1 h' i), ultrafilter_limit_add]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := product_submodule_bijective.2 X
    obtain ⟨T, rfl⟩ := product_submodule_bijective.2 Y
    simp only [← product_subobject_commutes_with_map, ← product_subobject_matrix_map, ← product_subobject_sup, rel_ultralimit, Pi.sup_apply, RelativeSubmoduleMeasure.rel_map]

def relative_submodule_measure : RelativeSubmoduleMeasure.{u} R := .reindex_bounded_family _ (product_subspace_measure 𝒰 M) (coordinate_submodule_relative_measure 𝒰 M)
end Ultra

section Closure
variable {M : int_102.{u} R} {Q : RelativeSubmoduleMeasure.{u} R} (φ : M.Hom Q.toint_102)

theorem pullback_distance_axioms : SubobjectDistanceAxioms M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  ree_100 h := Q.ree_100 (φ.mono h)
  rel_inf_right A B := by rw [φ.app_inf, Q.rel_inf_right]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.app_sup, φ.map_polynomial_action, φ.matrix_identity_2, Q.rel_map]

def represents_ultralimit (X : Q.toint_102.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def admissible_submodules (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], represents_ultralimit φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_iff_represents_ultralimit [i : Fintype ι] {X : Q.toint_102.Sub ι} : X.1 ∈ admissible_submodules φ ι ↔ represents_ultralimit φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem represents_ultralimit_app (A : M.Sub ι) : represents_ultralimit φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem image_submodule_family_axioms : SubmoduleFamilyAxioms R Q.W (admissible_submodules φ) where
  bot_mem ι _ := (mem_iff_represents_ultralimit (X := ⊥)).2 (by simpa using represents_ultralimit_app φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_iff_represents_ultralimit (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_inf_1 hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_iff_represents_ultralimit (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_sup_1 hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_iff_represents_ultralimit (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.map_polynomial_action] using tendsto_matrix_map t hA⟩
  mem_comap_of_mem_fixed t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_iff_represents_ultralimit (X := Sub.exi_108 t ⟨_, hX⟩)).2
      ⟨fun n => (A n).exi_108 t, by simpa only [φ.matrix_identity_2] using tendsto_matrix_preimage t hA⟩

def intertwining_congruence_data : int_102.{u} R := .reindex_bounded_family Q.W (admissible_submodules φ) (image_submodule_family_axioms φ)

def induced_submodule_morphism : (intertwining_congruence_data φ).Hom Q.toint_102 where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  map_polynomial_action _ _ := rfl
  matrix_identity_2 _ _ := rfl

def induced_submodule_hom : M.Hom (intertwining_congruence_data φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, mem_iff_represents_ultralimit.2 (represents_ultralimit_app φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  map_polynomial_action t A := Subtype.ext (congrArg Subtype.val (φ.map_polynomial_action t A) :)
  matrix_identity_2 t A := Subtype.ext (congrArg Subtype.val (φ.matrix_identity_2 t A) :)

def relative_submodule_measure_1 : RelativeSubmoduleMeasure.{u} R := .reindex_bounded_family (intertwining_congruence_data φ) _ (pullback_distance_axioms (induced_submodule_morphism φ))

theorem integral_polynomial_extension_lemma (X : (relative_submodule_measure_1 φ).toint_102.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((induced_submodule_morphism φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (mem_iff_represents_ultralimit (X := (induced_submodule_morphism φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchy_of_asymptotic {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem monotone_chain_complete_of_image_limit (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (relative_submodule_measure_1 φ).MonotoneChainCompleteness :=
  monotone_chain_complete_of_tendsto_zero fun ι _ X hX => by
    choose A hA using fun n : ℕ => integral_polynomial_extension_lemma φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have mab_100 : Tendsto (fun n => (φ.app ι (A n), (induced_submodule_morphism φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (induced_submodule_morphism φ).app ι (X n) := cauchy_sequence_criterion.2 (cauchy_sequence_criterion.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchy_of_asymptotic hX' mab_100)
    exact ⟨⟨Y.1, mem_iff_represents_ultralimit.2 ⟨A, hY⟩⟩, tendsto_iff_rel_sum_tendsto_zero.2 (tendsto_iff_rel_sum_tendsto_zero.1 (hY.congr_uniformity mab_100) :)⟩
end Closure

def exists_rational_shift_diagonal (𝒰 : Ultrafilter ℕ) (M : RelativeSubmoduleMeasure.{u} R) : M.toint_102.Hom (relative_submodule_measure 𝒰 fun _ => M).toint_102 :=
  Hom.product_hom fun _ => Hom.analytic_at_matrix_of M.toint_102

theorem diagonal_preserves_relation (𝒰 : Ultrafilter ℕ) (M : RelativeSubmoduleMeasure.{u} R) (A B : M.toint_102.Sub ι) :
    (relative_submodule_measure 𝒰 fun _ => M).rel ((exists_rational_shift_diagonal 𝒰 M).app ι A) ((exists_rational_shift_diagonal 𝒰 M).app ι B) = M.rel A B :=
  (rel_ultralimit 𝒰 (fun _ => M) _ _).trans (ultrafilter_limit_const 𝒰 _)

theorem tendsto_of_submodule_cauchy {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : RelativeSubmoduleMeasure.{u} R}
    {A : ℕ → M.toint_102.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (relative_submodule_measure 𝒰 fun _ => M).toint_102.Sub ι) (fun n => (exists_rational_shift_diagonal 𝒰 M).app ι (A n)) atTop
      (𝓝 (product_subobject_1 A)) := by
  refine tendsto_iff_rel_sum_tendsto_zero.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (rel_ultralimit 𝒰 (fun _ => M) _ _) (rel_ultralimit 𝒰 (fun _ => M) _ _)).trans
    (ultrafilter_limit_add 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto_ultrafilter_of_bounded_1 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem exists_spanning_matrix_decomposition (M : RelativeSubmoduleMeasure.{u} R) : ∃ (N : CompleteStrictRank.{u} R) (φ : M.toint_102.Hom N.toint_102),
    (∀ ι [Fintype ι] (B : N.toint_102.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := exists_rational_shift_diagonal (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := exists_complete_strict_rank_quotient (relative_submodule_measure_1 δ) <| monotone_chain_complete_of_image_limit δ fun ι _ A hA =>
    ⟨_, tendsto_of_submodule_cauchy Nat.hyperfilter_le_atTop (by simpa only [cauchy_sequence_criterion, δ, diagonal_preserves_relation] using hA)⟩
  refine ⟨N, φ.comp (induced_submodule_hom δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (diagonal_preserves_relation _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := integral_polynomial_extension_lemma δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end Ari_102.MatrixSubspaces_1
