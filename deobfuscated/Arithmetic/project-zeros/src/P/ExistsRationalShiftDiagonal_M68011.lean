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

theorem tendsto_ultrafilter_of_bounded_1 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (exists_pointwise_ultrafilter_limit 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem ultrafilter_limit_const (c : ℝ≥0∞) : exists_pointwise_ultrafilter_limit 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_ultrafilter_of_bounded_1 𝒰 _) tendsto_const_nhds

theorem ultrafilter_limit_add (a b : I → ℝ≥0∞) : exists_pointwise_ultrafilter_limit 𝒰 (fun i => a i + b i) = exists_pointwise_ultrafilter_limit 𝒰 a + exists_pointwise_ultrafilter_limit 𝒰 b :=
  tendsto_nhds_unique (tendsto_ultrafilter_of_bounded_1 𝒰 _) ((tendsto_ultrafilter_of_bounded_1 𝒰 a).add (tendsto_ultrafilter_of_bounded_1 𝒰 b))

variable (M : I → RelativeSubmoduleMeasure.{u} R)

def product_subspace_measure {ι : Type} [Fintype ι] (X Y : (int_102.wei_100 fun i => (M i).toint_102).Sub ι) : ℝ≥0∞ :=
  exists_pointwise_ultrafilter_limit 𝒰 fun i => (M i).rel (weighted_product_component X i) (weighted_product_component Y i)

section Comp
variable {N : I → int_102.{u} R}

private theorem translated_threshold_left_inverse {A : (int_102.wei_100 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : product_subobject_1 S = A) :
    weighted_product_component A = S := by
  subst h; exact components_of_assembled_submodule S

private theorem integral_structure_iteration_bound {A B : (int_102.wei_100 N).Sub ι} (h : A ≤ B) : weighted_product_component A ≤ weighted_product_component B :=
  product_subobject_le_iff.1 (by rwa [recover_submodule, recover_submodule])

private theorem coordinate_submodule_inf_1 (A B : (int_102.wei_100 N).Sub ι) : weighted_product_component (A ⊓ B) = weighted_product_component A ⊓ weighted_product_component B :=
  translated_threshold_left_inverse (by rw [product_subobject_inf_1, recover_submodule, recover_submodule])

private theorem coordinate_submodule_map_sup (t : Matrix κ ι R) (A : (int_102.wei_100 N).Sub ι) (B : (int_102.wei_100 N).Sub κ) :
    weighted_product_component (A.map t ⊔ B) = fun i => (weighted_product_component A i).map t ⊔ weighted_product_component B i := by
  refine translated_threshold_left_inverse ?_
  change product_subobject_1 ((fun i => (weighted_product_component A i).map t) ⊔ weighted_product_component B) = _
  rw [product_subobject_sup, product_subobject_commutes_with_map, recover_submodule, recover_submodule]

private theorem coordinate_submodule_matrix_transform (t : Matrix κ ι R) (B : (int_102.wei_100 N).Sub κ) :
    weighted_product_component (B.exi_108 t) = fun i => (weighted_product_component B i).exi_108 t :=
  translated_threshold_left_inverse (by rw [product_subobject_matrix_map, recover_submodule])
end Comp

theorem rel_ultralimit (S T : ∀ i, (M i).toint_102.Sub ι) :
    product_subspace_measure 𝒰 M (product_subobject_1 S) (product_subobject_1 T) = exists_pointwise_ultrafilter_limit 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [product_subspace_measure, components_of_assembled_submodule]

theorem coordinate_submodule_relative_measure : SubobjectDistanceAxioms (int_102.wei_100 fun i => (M i).toint_102) (product_subspace_measure 𝒰 M) :=
  ⟨fun h => by simp only [product_subspace_measure, fun i => (M i).ree_100 (integral_structure_iteration_bound h i), ultrafilter_limit_const],
    fun _ _ => by simp only [product_subspace_measure, coordinate_submodule_inf_1, Pi.inf_apply, RelativeSubmoduleMeasure.rel_inf_right],
    fun h h' => by
      simp only [product_subspace_measure, ← ultrafilter_limit_add, fun i => (M i).rel_add (integral_structure_iteration_bound h i) (integral_structure_iteration_bound h' i)],
    fun _ _ _ => by simp only [product_subspace_measure, coordinate_submodule_map_sup, coordinate_submodule_matrix_transform, RelativeSubmoduleMeasure.rel_map]⟩

def relative_submodule_measure : RelativeSubmoduleMeasure.{u} R := .reindex_bounded_family _ (product_subspace_measure 𝒰 M) (coordinate_submodule_relative_measure 𝒰 M)
end Ultra

section Closure
variable {M : int_102.{u} R} {Q : RelativeSubmoduleMeasure.{u} R} (φ : M.Hom Q.toint_102)

theorem pullback_distance_axioms : SubobjectDistanceAxioms M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.ree_100 (φ.mono h), fun _ _ => by simp only [Hom.app_inf, RelativeSubmoduleMeasure.rel_inf_right],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.app_sup, Hom.map_polynomial_action, Hom.matrix_identity_2, RelativeSubmoduleMeasure.rel_map]⟩

def represents_ultralimit (X : Q.toint_102.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def admissible_submodules (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], represents_ultralimit φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_iff_represents_ultralimit [i : Fintype ι] {X : Q.toint_102.Sub ι} : X.1 ∈ admissible_submodules φ ι ↔ represents_ultralimit φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem represents_ultralimit_app (A : M.Sub ι) : represents_ultralimit φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem image_submodule_family_axioms : SubmoduleFamilyAxioms R Q.W (admissible_submodules φ) := by
  constructor
  · intro ι _
    exact (mem_iff_represents_ultralimit (X := ⊥)).2 (φ.app_bot (ι := ι) ▸ represents_ultralimit_app φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_iff_represents_ultralimit (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (tendsto_inf_1 ha hb).congr fun n => (φ.app_inf _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_iff_represents_ultralimit (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (tendsto_sup_1 ha hb).congr fun n => (φ.app_sup _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (mem_iff_represents_ultralimit (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (tendsto_matrix_map t ha).congr fun n => (φ.map_polynomial_action t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_iff_represents_ultralimit (X := Sub.exi_108 t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).exi_108 t, (tendsto_matrix_preimage t hb).congr fun n => (φ.matrix_identity_2 t _).symm⟩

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
  obtain ⟨A, hA⟩ := (mem_iff_represents_ultralimit (φ := φ) (X := (induced_submodule_morphism φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

theorem cauchy_of_asymptotic {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

theorem monotone_chain_complete_of_image_limit (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (relative_submodule_measure_1 φ).MonotoneChainCompleteness := by
  refine monotone_chain_complete_of_tendsto_zero fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => integral_polynomial_extension_lemma φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have h_loc_19040 : Tendsto (fun n => (φ.app ι (A n), (induced_submodule_morphism φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have h_loc_8274 : CauchySeq fun n => (induced_submodule_morphism φ).app ι (X n) :=
    (cauchy_sequence_criterion (M := Q)).2 ((cauchy_sequence_criterion (M := relative_submodule_measure_1 φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (cauchy_of_asymptotic h_loc_8274 h_loc_19040)
  exact ⟨⟨Y.1, (mem_iff_represents_ultralimit (X := Y)).2 ⟨A, hY⟩⟩,
    (tendsto_iff_rel_sum_tendsto_zero (M := relative_submodule_measure_1 φ)).2 ((tendsto_iff_rel_sum_tendsto_zero (M := Q)).1 (hY.congr_uniformity h_loc_19040))⟩
end Closure

def exists_rational_shift_diagonal (𝒰 : Ultrafilter ℕ) (M : RelativeSubmoduleMeasure.{u} R) : M.toint_102.Hom (relative_submodule_measure 𝒰 fun _ => M).toint_102 :=
  Hom.product_hom fun _ => Hom.analytic_at_matrix_of M.toint_102

private theorem diagonal_app_eq_constant_product (𝒰 : Ultrafilter ℕ) (M : RelativeSubmoduleMeasure.{u} R) (A : M.toint_102.Sub ι) :
    (exists_rational_shift_diagonal 𝒰 M).app ι A = product_subobject_1 fun _ => A :=
  Hom.product_hom_app _ A

theorem diagonal_preserves_relation (𝒰 : Ultrafilter ℕ) (M : RelativeSubmoduleMeasure.{u} R) (A B : M.toint_102.Sub ι) :
    (relative_submodule_measure 𝒰 fun _ => M).rel ((exists_rational_shift_diagonal 𝒰 M).app ι A) ((exists_rational_shift_diagonal 𝒰 M).app ι B) = M.rel A B := by
  change product_subspace_measure 𝒰 (fun _ => M) _ _ = _
  rw [diagonal_app_eq_constant_product, diagonal_app_eq_constant_product, rel_ultralimit, ultrafilter_limit_const]

theorem tendsto_of_submodule_cauchy {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : RelativeSubmoduleMeasure.{u} R}
    {A : ℕ → M.toint_102.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (relative_submodule_measure 𝒰 fun _ => M).toint_102.Sub ι) (fun n => (exists_rational_shift_diagonal 𝒰 M).app ι (A n)) atTop
      (𝓝 (product_subobject_1 A)) := by
  refine (tendsto_iff_rel_sum_tendsto_zero (M := relative_submodule_measure 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := cauchy_sequence_criterion.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have exi_115 : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change product_subspace_measure 𝒰 (fun _ => M) _ _ + product_subspace_measure 𝒰 (fun _ => M) _ _ ≤ ε
  rw [diagonal_app_eq_constant_product, rel_ultralimit, rel_ultralimit, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (tendsto_ultrafilter_of_bounded_1 𝒰 _) (exi_115.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (tendsto_ultrafilter_of_bounded_1 𝒰 _) (exi_115.mono fun i hi => hk i hi n hn))

theorem exists_spanning_matrix_decomposition (M : RelativeSubmoduleMeasure.{u} R) : ∃ (N : CompleteStrictRank.{u} R) (φ : M.toint_102.Hom N.toint_102),
    (∀ ι [Fintype ι] (B : N.toint_102.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toint_102.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (relative_submodule_measure_1 (exists_rational_shift_diagonal 𝒰 M)).MonotoneChainCompleteness := by
    refine monotone_chain_complete_of_image_limit _ fun ι _ A hA => ⟨_, tendsto_of_submodule_cauchy h𝒰 ?_⟩
    rw [cauchy_sequence_criterion] at hA ⊢
    simpa only [diagonal_preserves_relation] using hA
  obtain ⟨N, ψ, hs, hr⟩ := exists_complete_strict_rank_quotient _ hc
  refine ⟨N, ψ.comp (induced_submodule_hom (exists_rational_shift_diagonal 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := integral_polynomial_extension_lemma (exists_rational_shift_diagonal 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [edist_eq_rel_add_rel] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (diagonal_preserves_relation 𝒰 M A B)

end Ari_102.MatrixSubspaces_1
