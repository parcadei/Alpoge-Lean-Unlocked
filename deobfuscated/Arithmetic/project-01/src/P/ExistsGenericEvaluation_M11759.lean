import Mathlib
import P.ValuativeRankOneBounds_M62595
import P.ExistsIntegralCommutatorExpansion_M78230
import P.CoefficientBoundOfAlgebraicIndependenc_M37629

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.Z.AnalyticSubfields

open EllipticFunctionArithmetic (complex_polynomial_relation IsCM_1 Alg_100)

noncomputable section

abbrev is_algebraic_of_integral_generators (K0 : IntermediateField ℚ ℂ) : Algebra K0 (DirectionalValuationData ℂ) :=
  (complex_constant_hom.comp (algebraMap K0 ℂ)).toAlgebra

theorem field_index_eq_max_minor (K0 : IntermediateField ℚ ℂ) (s : Set (DirectionalValuationData ℂ)) :
    directional_dimension K0 s = @AnalyticFieldExtensions_1.exi_111 K0 (DirectionalValuationData ℂ) _ _ (is_algebraic_of_integral_generators K0) s := rfl

theorem aeval_coordinate_sequences {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (DirectionalValuationData ℂ) (Fin n) _ _ (is_algebraic_of_integral_generators K0) (coordinate_sequences x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : DirectionalValuationData ℂ) := by
  letI : Algebra K0 (DirectionalValuationData ℂ) := is_algebraic_of_integral_generators K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem class_eq_zero_iff_eventually_zero (f : ℕ → ℂ) : ((f : DirectionalValuationData ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem coordinate_sequence_fields_eq (h_loc_14953 : AnalyticFieldExtensions_1.S.intermediate_field_polynomial_condition_41) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : eventual_vanishing_ideal_set K0 x = eventual_vanishing_ideal_set K0 y) :
    directional_dimension K0 (Set.range (coordinate_sequences x)) = directional_dimension K0 (Set.range (coordinate_sequences y)) := by
  rw [field_index_eq_max_minor, field_index_eq_max_minor]
  letI : Algebra K0 (DirectionalValuationData ℂ) := is_algebraic_of_integral_generators K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (coordinate_sequences x) p = 0 ↔ MvPolynomial.aeval (coordinate_sequences y) p = 0 := by
    intro p
    rw [aeval_coordinate_sequences, aeval_coordinate_sequences, class_eq_zero_iff_eventually_zero, class_eq_zero_iff_eventually_zero]
    exact Set.ext_iff.1 h p
  have := h_loc_14953 K0 (DirectionalValuationData ℂ) (DirectionalValuationData ℂ) (Fin n) (coordinate_sequences x) (coordinate_sequences y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem eventually_eq_of_finite {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem countable_adjoin {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem independence_base_extension {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (h_subset_119 : B ⊆ Set.range (algebraMap C' F)) :
    AnalyticFieldExtensions_1.exi_111 C' A + B.encard ≤ AnalyticFieldExtensions_1.exi_111 C A := by
  obtain ⟨J, blo_104⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp blo_104.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact h_subset_119) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ h_loc_14058
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, h_loc_14058⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset blo_104.subset hBA)
  rw [Set.encard_union_eq hdisj, blo_104.encard_eq_eRk] at h1
  exact h1

theorem algebraic_of_rank_zero {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : AnalyticFieldExtensions_1.exi_111 C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem rank_image_le (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    AnalyticFieldExtensions_1.exi_111 K0 (σ '' s) ≤ AnalyticFieldExtensions_1.exi_111 K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, blo_104⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have h_loc_24985 : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := blo_104.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp blo_104.indep
  rw [← h_loc_24985] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← blo_104.encard_eq_eRk, ← h_loc_24985, hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem algebraic_independent_of_comap_basis {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem rank_range_eq_encard {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AnalyticFieldExtensions_1.exi_111 K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem extend_algebraically_independent_coordinates (continuous_matrix_eq_1 : analytic_subfield_condition_1) (h_arg_9216 : matrix_pair_weight) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have h_loc_11813 : c = a := Subtype.ext hca
    rw [← h_loc_11813]
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := countable_adjoin (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := continuous_matrix_eq_1 K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := h_arg_9216 K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem coordinate_field_of_extension_hypotheses (h_loc_14953 : AnalyticFieldExtensions_1.S.intermediate_field_polynomial_condition_41) (finite_family_condition_37 : analytic_subfield_condition_6) (continuous_matrix_eq_1 : analytic_subfield_condition_1) (h_arg_9216 : matrix_pair_weight) (h_loc_20272 : eventual_vanishing_ideal_invariance) : coordinate_field := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have h_loc_1432 : Countable K0 := by
    rw [← hS]
    exact countable_adjoin _ S.countable_toSet
  have transcendence_basis_scaled_option : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas transcendence_basis_scaled_option using transcendence_basis_scaled_option
  obtain ⟨I, hI⟩ := eventually_eq_of_finite bas
  obtain ⟨tt, h_loc_16547⟩ := finite_family_condition_37 K0 h_loc_1432 (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := h_loc_16547.comp e e.injective
  have homogeneous_component_mem_move : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := transcendence_basis_scaled_option m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := extend_algebraically_independent_coordinates continuous_matrix_eq_1 h_arg_9216 K0 (x m) I (algebraic_independent_of_comap_basis hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using homogeneous_component_mem_move
  obtain ⟨hC', local_valuation_transfer_of_variable_family⟩ := h_loc_20272 n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let h_loc_1445 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ h_loc_1445 := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have h_loc_6560 : h_loc_1445.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [h_loc_1445, Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 h_loc_1445 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 h_loc_1445 ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_loc_8941 : ∀ i : I, t i ∈ h_loc_1445 := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have backward_orbit_weight_2 : Set.range t ⊆ Set.range (algebraMap h_loc_1445 ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_loc_8941 i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have eq_zero_of_image_eq_zero_1 : Function.Injective t := ht.injective
  have h_loc_2114 : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, eq_zero_of_image_eq_zero_1.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic h_loc_1445 (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply algebraic_of_rank_zero (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := independence_base_extension (C := K0) (C' := h_loc_1445) (Set.range (x' m)) (Set.range t) hBt hsub backward_orbit_weight_2
    have hb := transcendence_basis_scaled_option m
    rw [hm] at hb
    have h2 : AnalyticFieldExtensions_1.exi_111 K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← rank_range_eq_encard hb]
      exact rank_image_le K0 (σ m) _
    rw [h_loc_2114] at h1
    have h3 := h1.trans h2
    generalize AnalyticFieldExtensions_1.exi_111 h_loc_1445 (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have h_loc_6063 : coordinate_sequence_condition_1 h_loc_1445 x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have h_loc_3471 := hAlg h_loc_1445 h_loc_6560 x' r h_loc_6063 halg
  have hrk := coordinate_sequence_fields_eq h_loc_14953 K0 x' x local_valuation_transfer_of_variable_family
  rw [← hrk]
  rw [field_index_eq_max_minor] at h_loc_3471 ⊢
  letI iK : Algebra K0 (DirectionalValuationData ℂ) := is_algebraic_of_integral_generators K0
  letI iK' : Algebra h_loc_1445 (DirectionalValuationData ℂ) := is_algebraic_of_integral_generators h_loc_1445
  have h_loc_15221 := @IsScalarTower.of_algebraMap_eq K0 h_loc_1445 (DirectionalValuationData ℂ) _ _ _ _ (is_algebraic_of_integral_generators h_loc_1445) (is_algebraic_of_integral_generators K0)
    (fun _ => rfl)
  let submodule_size_bound : ℂ →ₐ[K0] DirectionalValuationData ℂ := { complex_constant_hom with commutes' := fun _ => rfl }
  have h_inj_164 : Function.Injective submodule_size_bound := submodule_size_bound.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (submodule_size_bound ∘ t) → DirectionalValuationData ℂ) :=
    (ht.map' h_inj_164).to_subtype_range
  have hBA : Set.range (submodule_size_bound ∘ t) ⊆ Set.range (coordinate_sequences x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : DirectionalValuationData ℂ) = (((fun _ => t i) : ℕ → ℂ) : DirectionalValuationData ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have h_subset_119 : Set.range (submodule_size_bound ∘ t) ⊆ Set.range (algebraMap h_loc_1445 (DirectionalValuationData ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, h_loc_8941 i⟩, rfl⟩
  have h_loc_6437 := @independence_base_extension K0 h_loc_1445 (DirectionalValuationData ℂ) _ _ _ _ (is_algebraic_of_integral_generators h_loc_1445) (is_algebraic_of_integral_generators K0) h_loc_15221
    (Set.range (coordinate_sequences x')) _ hBs hBA h_subset_119
  have h_loc_4990 : (Set.range (submodule_size_bound ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (h_inj_164.comp eq_zero_of_image_eq_zero_1).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [h_loc_4990] at h_loc_6437
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, par_101⟩ := (hI.and hC.1).exists
    have hb := transcendence_basis_scaled_option m
    rw [hm1] at hb
    rw [← rank_range_eq_encard hb]
    exact par_101.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + AnalyticFieldExtensions_1.exi_111 h_loc_1445 (Set.range (coordinate_sequences x'))) + I.encard :=
        add_le_add h_loc_3471 hw
    _ = r + (AnalyticFieldExtensions_1.exi_111 h_loc_1445 (Set.range (coordinate_sequences x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + AnalyticFieldExtensions_1.exi_111 K0 (Set.range (coordinate_sequences x')) := add_le_add le_rfl h_loc_6437

open Filter Topology

def primrec_reindex_representation (s : analytic_parameter_space) : analytic_on_complex_ball →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : analytic_parameter_space => ℂ) s).comp analytic_on_complex_ball.val

theorem analytic_evaluation_apply (s : analytic_parameter_space) (f : analytic_on_complex_ball) : primrec_reindex_representation s f = (f : analytic_parameter_space → ℂ) s := rfl

theorem analytic_eq_zero_iff_pointwise (f : analytic_on_complex_ball) : f = 0 ↔ ∀ s, (f : analytic_parameter_space → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem eval_function_apply {σ : Type} (f : σ → analytic_on_complex_ball) (H : MvPolynomial σ ℂ) (s : analytic_parameter_space) :
    (MvPolynomial.aeval f H : analytic_parameter_space → ℂ) s = MvPolynomial.eval (fun j => (f j : analytic_parameter_space → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (primrec_reindex_representation s) H
  rw [analytic_evaluation_apply] at h
  rw [h]
  rfl

theorem map_aeval_to_fraction_field [IsDomain analytic_on_complex_ball] {σ : Type} (f : σ → analytic_on_complex_ball) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (f j)) H =
      algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ analytic_on_complex_ball (FractionRing analytic_on_complex_ball)) H).symm

theorem pointwise_polynomial_evaluation [IsDomain analytic_on_complex_ball] {σ : Type} (f : σ → analytic_on_complex_ball) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (f j)) H = 0 ↔
      ∀ s : analytic_parameter_space, MvPolynomial.eval (fun j => (f j : analytic_parameter_space → ℂ) s) H = 0 := by
  rw [map_aeval_to_fraction_field, map_eq_zero_iff _ (IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)), analytic_eq_zero_iff_pointwise]
  simp only [eval_function_apply]

theorem fin_pair_eq_vector {β : Type} (u v : β) (f : Fin 2 → β) (eq_zero_of_rat_mul_integral : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact eq_zero_of_rat_mul_integral
  · exact hf1

theorem aeval_binary_polynomial_apply [IsDomain analytic_on_complex_ball] (f1 f2 : analytic_on_complex_ball) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f1, algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f2] H = 0 ↔
      ∀ s : analytic_parameter_space, MvPolynomial.eval ![(f1 : analytic_parameter_space → ℂ) s, (f2 : analytic_parameter_space → ℂ) s] H = 0 := by
  have h := pointwise_polynomial_evaluation ![f1, f2] H
  have e1 : (fun j => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (![f1, f2] j)) =
      ![algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f1, algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f2] :=
    fin_pair_eq_vector _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : analytic_on_complex_ball) : analytic_parameter_space → ℂ) s) = ![(f1 : analytic_parameter_space → ℂ) s, (f2 : analytic_parameter_space → ℂ) s] :=
    fin_pair_eq_vector _ _ _ rfl rfl
  rw [e2]

theorem const_mem_analytic_algebra (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : analytic_parameter_space => f s) ∈ analytic_on_complex_ball := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : analytic_parameter_space, (fun s : analytic_parameter_space => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem complex_factor_eq_elliptic_factor {w : ℂ} (hw : 0 < w.im) : AnalyticFieldExtensions_1.complex_differential_factor w = EllipticFunctionArithmetic.complex_differential_factor w := by
  unfold AnalyticFieldExtensions_1.complex_differential_factor EllipticFunctionArithmetic.complex_differential_factor
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem complex_factor_eq_modular_function {w : ℂ} (hw : 0 < w.im) : AnalyticFieldExtensions_1.complex_differential_factor w = EllipticFunctionArithmetic.modular_function ⟨w, hw⟩ := by
  unfold AnalyticFieldExtensions_1.complex_differential_factor
  rw [dif_pos hw]

theorem complex_factor_self_relation {w : ℂ} (hw : 0 < w.im) : complex_polynomial_relation 1 (AnalyticFieldExtensions_1.complex_differential_factor w) (AnalyticFieldExtensions_1.complex_differential_factor w) := by
  rw [complex_factor_eq_modular_function hw]
  exact EllipticFunctionArithmetic.modular_function_self_relation _

theorem analytic_at_differential_factor_1 (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ AnalyticFieldExtensions_1.complex_differential_factor w := by
  have hopen : IsOpen EllipticFunctionArithmetic.matrix_point_compatibility := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : EllipticFunctionArithmetic.matrix_point_compatibility ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ EllipticFunctionArithmetic.complex_differential_factor w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (complex_factor_eq_elliptic_factor hu).symm

theorem analytic_at_complex_factor_comp (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => AnalyticFieldExtensions_1.complex_differential_factor (f s)) t :=
  ((analytic_at_differential_factor_1 hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem continuous_on_differential_factor (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (has_fderiv_at_im_of_has_deriv_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => AnalyticFieldExtensions_1.complex_differential_factor (f t)) (Set.Icc 0 1) :=
  fun t ht => ((analytic_at_differential_factor_1 hJ1 (has_fderiv_at_im_of_has_deriv_at t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem path_eq_near_endpoint {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem continuous_eval_eval (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem polynomial_relation_on_interval (h_arg_9230 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, complex_polynomial_relation N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, complex_polynomial_relation N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (EllipticFunctionArithmetic.not_complex_relation_zero _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := h_arg_9230 N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (continuous_eval_eval Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := path_eq_near_endpoint hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem constant_on_unit_interval {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : analytic_parameter_space, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : analytic_parameter_space := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := path_eq_near_endpoint hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem mem_closure_iff_algebraic {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem adjoin_mem_matroid_closure {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [mem_closure_iff_algebraic]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem mem_closure_of_linear_relation {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have h_ne_zero_861 : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff h_ne_zero_861).2 (by rw [mul_comm]; exact h)
  apply adjoin_mem_matroid_closure
  rw [hu]
  exact div_mem hB hA

theorem algebraic_of_quadratic_over_adjoin {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (nor_101 : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [mem_closure_iff_algebraic]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact nor_101 (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem not_independent_of_algebraic_relation {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have wed_100 := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd wed_100 huv
    · exact absurd wed_100.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := fin_pair_eq_vector _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem rank_le_one_of_binary_relation {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    AnalyticFieldExtensions_1.exi_111 C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ AnalyticFieldExtensions_1.exi_111 C S := by
    have h1 : (1 : ℕ∞) < AnalyticFieldExtensions_1.exi_111 C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, h_ne_zero_173⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact not_independent_of_algebraic_relation huv hI H hH h_ne_zero_173

theorem exists_nonzero_polynomial_relation_2 {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : AnalyticFieldExtensions_1.exi_111 C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra eva_108
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact eva_108 ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem exists_relation_of_scaled_pair {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have local_valuation_transfer_of_variable_family : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [local_valuation_transfer_of_variable_family, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply fin_pair_eq_vector <;> simp
    rw [hf]
    exact h

theorem exists_generic_evaluation (h_arg_14378 : rank_one_analytic_subfield_condition) (com_109 : IntermediateField ℚ ℂ) [Countable com_109] {n : ℕ}
    (mv_polynomial_valuation_condition : Fin n → analytic_on_complex_ball) :
    ∃ s0 : analytic_parameter_space, ∀ p : MvPolynomial (Fin n) com_109,
      MvPolynomial.aeval (fun i => (mv_polynomial_valuation_condition i : analytic_parameter_space → ℂ) s0) p = 0 →
        ∀ s : analytic_parameter_space, MvPolynomial.aeval (fun i => (mv_polynomial_valuation_condition i : analytic_parameter_space → ℂ) s) p = 0 := by
  let sum_range_mul_projector : MvPolynomial (Fin n) com_109 → analytic_on_complex_ball := fun p =>
    MvPolynomial.aeval mv_polynomial_valuation_condition (MvPolynomial.map (algebraMap com_109 ℂ) p)
  have hfp : ∀ p s, (sum_range_mul_projector p : analytic_parameter_space → ℂ) s = MvPolynomial.aeval (fun i => (mv_polynomial_valuation_condition i : analytic_parameter_space → ℂ) s) p := by
    intro p s
    simp only [sum_range_mul_projector]
    rw [eval_function_apply, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) com_109) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let CoprimeTripleSequence : Set analytic_parameter_space := ⋃ p ∈ {p : MvPolynomial (Fin n) com_109 | sum_range_mul_projector p ≠ 0},
    {s | (sum_range_mul_projector p : analytic_parameter_space → ℂ) s = 0}
  have h_loc_24408 : CoprimeTripleSequence.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      h_arg_14378 (sum_range_mul_projector p : analytic_parameter_space → ℂ) (sum_range_mul_projector p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set analytic_parameter_space).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk analytic_parameter_space ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : analytic_parameter_space, s0 ∉ CoprimeTripleSequence := by
    by_contra hc
    push_neg at hc
    exact hunc (h_loc_24408.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra eva_108
  have hp0 : sum_range_mul_projector p ≠ 0 := by
    intro h
    apply eva_108
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (sum_range_mul_projector p : analytic_parameter_space → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem aeval_map_complex_coefficients [IsDomain analytic_on_complex_ball] (com_109 : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing analytic_on_complex_ball) (p : MvPolynomial (Fin n) com_109) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap com_109 ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem countable_adjoin_selected_coordinates (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (summand_witt_lift : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (adjoin_selected_coordinates K0 summand_witt_lift J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := countable_adjoin (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact countable_adjoin (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image summand_witt_lift).countable)

theorem algebraic_adjoin_transfer (com_109 : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ com_109) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin Alg_100 ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin com_109 ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin Alg_100 ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin com_109 ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) com_109 ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((com_109 : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v wed_100
      rcases wed_100 with wed_100 | wed_100
      · left
        exact hQb wed_100
      · right
        exact wed_100
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin Alg_100 ({x} : Set ℂ) →+* IntermediateField.adjoin com_109 ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin Alg_100 ({x} : Set ℂ))
      (IntermediateField.adjoin com_109 ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin Alg_100 ({x} : Set ℂ))
      (IntermediateField.adjoin com_109 ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin com_109 ({x} : Set ℂ))

theorem analytic_fraction_derivation [IsDomain analytic_on_complex_ball] (D : Derivation ℂ (FractionRing analytic_on_complex_ball) (FractionRing analytic_on_complex_ball))
    (hD : ∀ f : analytic_on_complex_ball, ∃ g : analytic_on_complex_ball, (g : analytic_parameter_space → ℂ) = det_eq_vandermonde_sum f ∧
      D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f) = algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) g)
    (f u w : analytic_on_complex_ball) (h : ∀ s, det_eq_vandermonde_sum f s = det_eq_vandermonde_sum u s * (w : analytic_parameter_space → ℂ) s) :
    D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) f) =
      D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) u) * algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) w := by
  obtain ⟨invariant_eq_prod_one_sub_sq, hgf, hDf⟩ := hD f
  obtain ⟨is_unit_det_of_mem_group, hgu, h_loc_14607⟩ := hD u
  have hg : invariant_eq_prod_one_sub_sq = is_unit_det_of_mem_group * w := by
    apply Subtype.ext
    funext s
    show (invariant_eq_prod_one_sub_sq : analytic_parameter_space → ℂ) s = (is_unit_det_of_mem_group : analytic_parameter_space → ℂ) s * (w : analytic_parameter_space → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, h_loc_14607, hg, map_mul]

theorem analytic_cubic_ratio_identity [IsDomain analytic_on_complex_ball] (Q R X : analytic_on_complex_ball) (hQR : ∀ s, (Q : analytic_parameter_space → ℂ) s ^ 3 ≠ (R : analytic_parameter_space → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : analytic_parameter_space → ℂ) s ^ 3 / ((Q : analytic_parameter_space → ℂ) s ^ 3 - (R : analytic_parameter_space → ℂ) s ^ 2) =
      (X : analytic_parameter_space → ℂ) s) (s0 : analytic_parameter_space) :
    1728 * algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) Q ^ 3 /
        (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) Q ^ 3 - algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) R ^ 2) =
      algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) X := by
  have h_loc_18830 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)
  have hden : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) Q ^ 3 - algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := h_loc_18830 (by rw [h0, map_zero])
    have h2 := congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : analytic_on_complex_ball) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : analytic_parameter_space → ℂ) s ^ 3 - (R : analytic_parameter_space → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem exists_maximal_independent_subset {n : ℕ} (U : Finset (Fin n)) (CanonicalAnticommutationRelations : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, CanonicalAnticommutationRelations i k → CanonicalAnticommutationRelations k i) (hrefl : ∀ i, CanonicalAnticommutationRelations i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ CanonicalAnticommutationRelations i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, CanonicalAnticommutationRelations i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ CanonicalAnticommutationRelations i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, h_arg_6196, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at h_arg_6196
  refine ⟨T1, h_arg_6196.1, h_arg_6196.2, fun i hi => ?_⟩
  by_cases h_mem_2404 : i ∈ T1
  · exact ⟨i, h_mem_2404, hrefl i⟩
  by_contra hno
  push_neg at hno
  have h_mem_1598 : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi h_arg_6196.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact h_arg_6196.2 x hx y hy hxy
  have h1 := hmax _ h_mem_1598
  rw [Finset.card_insert_of_notMem h_mem_2404] at h1
  omega


section gen
variable [IsDomain analytic_on_complex_ball] [FaithfulSMul ℂ (FractionRing analytic_on_complex_ball)]

theorem adjoin_mem_of_analytic_pair_relation (S : Set (FractionRing analytic_on_complex_ball)) (p q r s w v : analytic_on_complex_ball) (s0 : analytic_parameter_space)
    (hp : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (dif_105 : (p : analytic_parameter_space → ℂ) s0 * (s : analytic_parameter_space → ℂ) s0 - (q : analytic_parameter_space → ℂ) s0 * (r : analytic_parameter_space → ℂ) s0 ≠ 0) :
    algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing analytic_on_complex_ball)).closure S := by
  have h_loc_18830 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)
  have hA : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine mem_closure_of_linear_relation S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨h_ne_zero_861, hB0⟩ := hc
    have hA1 : (r : analytic_parameter_space → ℂ) s0 * (w : analytic_parameter_space → ℂ) s0 + (s : analytic_parameter_space → ℂ) s0 = 0 :=
      congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s0) (h_loc_18830 (h_ne_zero_861.trans (map_zero _).symm))
    have hB1 : (p : analytic_parameter_space → ℂ) s0 * (w : analytic_parameter_space → ℂ) s0 + (q : analytic_parameter_space → ℂ) s0 = 0 :=
      congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s0) (h_loc_18830 (hB0.trans (map_zero _).symm))
    apply dif_105
    linear_combination ((p : analytic_parameter_space → ℂ) s0) * hA1 - ((r : analytic_parameter_space → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball)) (by rw [hm]; exact mul_comm _ _)

theorem adjoin_mem_of_analytic_ratio (S : Set (FractionRing analytic_on_complex_ball)) (p q r s v : analytic_on_complex_ball) (s0 : analytic_parameter_space)
    (hp : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : analytic_parameter_space → ℂ) s0 ≠ 0) :
    algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing analytic_on_complex_ball)).closure S := by
  have h_loc_18830 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)
  refine algebraic_of_quadratic_over_adjoin S _ (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) r)
    (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) s - algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) p)
    (- algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s0) (h_loc_18830 (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing analytic_on_complex_ball) * h2

theorem adjoin_mem_of_scaled_analytic_relation (S : Set (FractionRing analytic_on_complex_ball)) (p q r s w : analytic_on_complex_ball) (c : ℂ) (s0 : analytic_parameter_space)
    (hp : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ analytic_on_complex_ball c * (r * w + s))
    (dif_105 : (p : analytic_parameter_space → ℂ) s0 * (s : analytic_parameter_space → ℂ) s0 - (q : analytic_parameter_space → ℂ) s0 * (r : analytic_parameter_space → ℂ) s0 ≠ 0) :
    algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing analytic_on_complex_ball)).closure S := by
  have h_loc_18830 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)
  have hc : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (algebraMap ℂ analytic_on_complex_ball c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (p - algebraMap ℂ analytic_on_complex_ball c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (algebraMap ℂ analytic_on_complex_ball c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine mem_closure_of_linear_relation S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨h_ne_zero_861, hB0⟩ := hcon
    have hA1 : (p : analytic_parameter_space → ℂ) s0 - c * (r : analytic_parameter_space → ℂ) s0 = 0 :=
      congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s0) (h_loc_18830 (h_ne_zero_861.trans (map_zero _).symm))
    have hB1 : c * (s : analytic_parameter_space → ℂ) s0 - (q : analytic_parameter_space → ℂ) s0 = 0 :=
      congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s0) (h_loc_18830 (hB0.trans (map_zero _).symm))
    apply dif_105
    linear_combination ((s : analytic_parameter_space → ℂ) s0) * hA1 + ((r : analytic_parameter_space → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball)) (by linear_combination hm)

end gen

theorem analytic_matrix_path_criterion [IsDomain analytic_on_complex_ball] [FaithfulSMul ℂ (FractionRing analytic_on_complex_ball)] {n : ℕ} (T FilteredCoefficientConditions : Finset (Fin n)) (a : Fin n → Fin n)
    (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (summand_witt_lift : Fin n → ℂ) (h_loc_24376 : ValuativeRankOneBounds T FilteredCoefficientConditions a summand_witt_lift) (h_loc_16116 : matrix_orbit_condition IndependentResidueFamily a FilteredCoefficientConditions g z)
    (J : Finset (Fin n)) (blo_104 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → analytic_on_complex_ball) (int_109 : ∀ i s, (Z i : analytic_parameter_space → ℂ) s = z s i) :
    ∃ S : Set (FractionRing analytic_on_complex_ball),
      AnalyticFieldExtensions_1.exi_111 ℂ S ≤ 1 + ((T.card - ((J \ FilteredCoefficientConditions).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing analytic_on_complex_ball)).closure S := by
  classical
  obtain ⟨hgA, -, -, exists_ad_nilpotent_eigenvector_of_row_pairings, hH⟩ := h_loc_16116
  obtain ⟨-, h_arg_13672, -, hoff⟩ := h_loc_24376
  have hIoo : ∀ s : analytic_parameter_space, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : analytic_parameter_space := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_loc_18830 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing analytic_on_complex_ball)
  let ConvexEquivariantParametrization : Fin n → Fin 2 → Fin 2 → analytic_on_complex_ball := fun i r s =>
    ⟨fun u => g u i r s, const_mem_analytic_algebra _ (hgA i r s).2⟩
  let h_loc_13145 : Set (FractionRing analytic_on_complex_ball) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (ConvexEquivariantParametrization q.1 q.2.1 q.2.2))
  let X := (J \ FilteredCoefficientConditions).image a
  let integral_matrix_candidates : Set (FractionRing analytic_on_complex_ball) := (fun k => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z k)) '' ↑(T \ X)
  have h_loc_732 : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have h_loc_24264 : ∀ S : Set (FractionRing analytic_on_complex_ball), h_loc_13145 ⊆ S → ∀ i r s,
      algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (ConvexEquivariantParametrization i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have h_loc_2849 : ∀ i, ConvexEquivariantParametrization i 0 0 * Z (a i) + ConvexEquivariantParametrization i 0 1 = Z i * (ConvexEquivariantParametrization i 1 0 * Z (a i) + ConvexEquivariantParametrization i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : analytic_parameter_space → ℂ) s + g s i 0 1 =
      (Z i : analytic_parameter_space → ℂ) s * (g s i 1 0 * (Z (a i) : analytic_parameter_space → ℂ) s + g s i 1 1)
    rw [int_109, int_109]
    exact ((exists_ad_nilpotent_eigenvector_of_row_pairings s (hIoo s)).2 i).2.2.1
  have dif_105 : ∀ i (s : analytic_parameter_space), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((exists_ad_nilpotent_eigenvector_of_row_pairings s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (ConvexEquivariantParametrization i 0 0 : analytic_parameter_space → ℂ) s0 * (ConvexEquivariantParametrization i 1 1 : analytic_parameter_space → ℂ) s0 -
      (ConvexEquivariantParametrization i 0 1 : analytic_parameter_space → ℂ) s0 * (ConvexEquivariantParametrization i 1 0 : analytic_parameter_space → ℂ) s0 ≠ 0 := fun i => dif_105 i s0
  have coefficient_linear_map_3 : ∀ i, ∀ S : Set (FractionRing analytic_on_complex_ball), h_loc_13145 ⊆ S →
      algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z (a i)) ∈ S →
        algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z i) ∈ M.closure S := fun i S h_le_6322 hZS =>
    adjoin_mem_of_analytic_pair_relation S _ _ _ _ _ _ s0 (h_loc_24264 S h_le_6322 _ _ _) (h_loc_24264 S h_le_6322 _ _ _) (h_loc_24264 S h_le_6322 _ _ _)
      (h_loc_24264 S h_le_6322 _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (h_loc_2849 i) (hdet' i)
  have commute_adjoin_of_commute_pow : ∀ i ∈ FilteredCoefficientConditions, ∀ S : Set (FractionRing analytic_on_complex_ball), h_loc_13145 ⊆ S →
      algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z i) ∈ M.closure S := by
    intro i hi S h_le_6322
    have hm := h_loc_2849 i
    rw [h_arg_13672 i hi] at hm
    exact adjoin_mem_of_analytic_ratio S _ _ _ _ _ s0 (h_loc_24264 S h_le_6322 _ _ _) (h_loc_24264 S h_le_6322 _ _ _) (h_loc_24264 S h_le_6322 _ _ _)
      (h_loc_24264 S h_le_6322 _ _ _) hm (((exists_ad_nilpotent_eigenvector_of_row_pairings s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ FilteredCoefficientConditions → ∀ S : Set (FractionRing analytic_on_complex_ball), h_loc_13145 ⊆ S →
      algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S h_le_6322
    have hconst : Z j = algebraMap ℂ analytic_on_complex_ball (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : analytic_parameter_space → ℂ) s = z 0 j
      rw [int_109]
      exact (blo_104 j).1 hj s (hIoo s)
    have hm := h_loc_2849 j
    rw [hconst] at hm
    exact adjoin_mem_of_scaled_analytic_relation S _ _ _ _ _ _ s0 (h_loc_24264 S h_le_6322 _ _ _) (h_loc_24264 S h_le_6322 _ _ _) (h_loc_24264 S h_le_6322 _ _ _)
      (h_loc_24264 S h_le_6322 _ _ _) hm (hdet' j)
  have h_mem_1063 : ∀ i, algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z i) ∈ M.closure (h_loc_13145 ∪ integral_matrix_candidates) := by
    intro i
    by_cases hi : i ∈ FilteredCoefficientConditions
    · exact commute_adjoin_of_commute_pow i hi _ Set.subset_union_left
    · obtain ⟨h_loc_10277, -, -⟩ := hoff i hi
      have h_mem_1674 : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z (a i)) ∈ M.closure (h_loc_13145 ∪ integral_matrix_candidates) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, h_ne_28⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← h_ne_28]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨h_loc_10277, hX⟩), rfl⟩)
      have h1 := coefficient_linear_map_3 i (h_loc_13145 ∪ {algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 h_mem_1674)) h1
  have continuous_matrix_eq : AnalyticFieldExtensions_1.exi_111 ℂ h_loc_13145 ≤ 1 := by
    apply rank_le_one_of_binary_relation
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, h_ne_zero_173, h_mem_1351⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, h_ne_zero_173, (aeval_binary_polynomial_apply _ _ H).2 (fun s => h_mem_1351 s (hIoo s))⟩
  have h_le_7113 : AnalyticFieldExtensions_1.exi_111 ℂ integral_matrix_candidates ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard integral_matrix_candidates).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset h_loc_732]
  refine ⟨h_loc_13145 ∪ integral_matrix_candidates, ?_, h_mem_1063⟩
  calc AnalyticFieldExtensions_1.exi_111 ℂ (h_loc_13145 ∪ integral_matrix_candidates) ≤ AnalyticFieldExtensions_1.exi_111 ℂ h_loc_13145 + AnalyticFieldExtensions_1.exi_111 ℂ integral_matrix_candidates := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add continuous_matrix_eq h_le_7113

theorem analytic_extension_of_sequence_estimate [IsDomain analytic_on_complex_ball] [FaithfulSMul ℂ (FractionRing analytic_on_complex_ball)] (h_arg_10247 : AnalyticFieldExtensions_1.analytic_polynomial_condition_local) (h_loc_15299 : intermediate_field_condition_88)
    (h_le_7490 : coordinate_valuation_1) (pol_110 : adjoint_mem_and_neg_eigenvalue) (h_arg_9230 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition) (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) {n : ℕ} (T FilteredCoefficientConditions : Finset (Fin n))
    (a : Fin n → Fin n) (IndependentResidueFamily : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (summand_witt_lift : Fin n → ℂ)
    (h_loc_24376 : ValuativeRankOneBounds T FilteredCoefficientConditions a summand_witt_lift) (h_loc_16116 : matrix_orbit_condition IndependentResidueFamily a FilteredCoefficientConditions g z) (J : Finset (Fin n))
    (blo_104 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (h_loc_6874 : Disjoint T1 J) (h_loc_4492 : T1.Nonempty)
    (hlo_148 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (z t i)) (AnalyticFieldExtensions_1.complex_differential_factor (z t k)))
    (Z mv_polynomial_valuation_condition : Fin n → analytic_on_complex_ball) (int_109 : ∀ i s, (Z i : analytic_parameter_space → ℂ) s = z s i)
    (h_loc_24945 : ∀ i s, (mv_polynomial_valuation_condition i : analytic_parameter_space → ℂ) s = AnalyticFieldExtensions_1.complex_differential_factor (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ FilteredCoefficientConditions).image a).card : ℕ) : ℕ∞) +
      AnalyticFieldExtensions_1.exi_111 ℂ ((fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) '' ↑T1) := by
  classical
  have h_loc_20815 := h_loc_16116
  obtain ⟨-, h_analytic_18, -, exists_ad_nilpotent_eigenvector_of_row_pairings, -⟩ := h_loc_16116
  have has_fderiv_at_im_of_has_deriv_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((exists_ad_nilpotent_eigenvector_of_row_pairings t ht).2 i).1
  have hIoo : ∀ s : analytic_parameter_space, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : analytic_parameter_space := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_loc_18830 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing analytic_on_complex_ball)
  have hz : ∀ i (s : analytic_parameter_space), 0 < ((Z i : analytic_parameter_space → ℂ) s).im := fun i s => by
    rw [int_109]
    exact has_fderiv_at_im_of_has_deriv_at s (hIoo s) i
  have h_exists_72 : ∀ i, i ∉ J → ∃ s s' : analytic_parameter_space, (Z i : analytic_parameter_space → ℂ) s ≠ (Z i : analytic_parameter_space → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [blo_104]
    exact constant_on_unit_interval (h_analytic_18 i).1 (fun s s' => by
      show z s i = z s' i
      rw [← int_109, ← int_109]
      exact hc s s')
  have h_loc_6682 := fun i => h_le_7490 (Z i : analytic_parameter_space → ℂ) (Z i).2 (hz i)
  let is_term_binary_apply : Fin n → analytic_on_complex_ball := fun i => ⟨_, (h_loc_6682 i).1⟩
  let modular_divisibility : Fin n → analytic_on_complex_ball := fun i => ⟨_, (h_loc_6682 i).2.1⟩
  let RationalGradedStabilizer : Fin n → analytic_on_complex_ball := fun i => ⟨_, (h_loc_6682 i).2.2.1⟩
  let differential_height_family_condition : Fin n → analytic_on_complex_ball := fun i => ⟨_, (h_loc_6682 i).2.2.2.1⟩
  have heqs : ∀ i (s : analytic_parameter_space),
      det_eq_vandermonde_sum (modular_divisibility i) s = det_eq_vandermonde_sum (is_term_binary_apply i) s * ((modular_divisibility i : analytic_parameter_space → ℂ) s ^ 2 - (RationalGradedStabilizer i : analytic_parameter_space → ℂ) s) ∧
      det_eq_vandermonde_sum (RationalGradedStabilizer i) s = det_eq_vandermonde_sum (is_term_binary_apply i) s * (4 * ((modular_divisibility i : analytic_parameter_space → ℂ) s * (RationalGradedStabilizer i : analytic_parameter_space → ℂ) s -
        (differential_height_family_condition i : analytic_parameter_space → ℂ) s)) ∧
      det_eq_vandermonde_sum (differential_height_family_condition i) s = det_eq_vandermonde_sum (is_term_binary_apply i) s * (6 * ((modular_divisibility i : analytic_parameter_space → ℂ) s * (differential_height_family_condition i : analytic_parameter_space → ℂ) s -
        (RationalGradedStabilizer i : analytic_parameter_space → ℂ) s ^ 2)) ∧
      (RationalGradedStabilizer i : analytic_parameter_space → ℂ) s ^ 3 ≠ (differential_height_family_condition i : analytic_parameter_space → ℂ) s ^ 2 ∧
      1728 * (RationalGradedStabilizer i : analytic_parameter_space → ℂ) s ^ 3 / ((RationalGradedStabilizer i : analytic_parameter_space → ℂ) s ^ 3 - (differential_height_family_condition i : analytic_parameter_space → ℂ) s ^ 2) =
        (mv_polynomial_valuation_condition i : analytic_parameter_space → ℂ) s := by
    intro i s
    have h := (h_loc_6682 i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := h
    refine ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, ?_⟩
    rw [h_loc_24945, ← int_109]
    exact integral_polynomial_hypothesis_of_aux_conditions
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with h_arg_4609
  have hc0 : c0 ≠ 0 := by
    rw [h_arg_4609]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, is_term_binary_apply j = algebraMap ℂ analytic_on_complex_ball c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : analytic_parameter_space → ℂ) s / 12 = c0 * (Z j : analytic_parameter_space → ℂ) s
    rw [h_arg_4609]
    ring
  have h_loc_16547 : ∀ j, algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply j) =
      algebraMap ℂ (FractionRing analytic_on_complex_ball) c0 * algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold intermediate_field_condition_88 at h_loc_15299
  obtain ⟨D, hD1, analytic_norm_bound_eq⟩ := @h_loc_15299 inferInstance
  haveI : Nonempty T1 := ⟨⟨h_loc_4492.choose, h_loc_4492.choose_spec⟩⟩
  have h_loc_9617 : ∀ i : T1, D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := analytic_norm_bound_eq _ h0
    rw [IsScalarTower.algebraMap_apply ℂ analytic_on_complex_ball (FractionRing analytic_on_complex_ball)] at hc
    have nor_101 := h_loc_18830 hc
    obtain ⟨s, s', hss⟩ := h_exists_72 i (Finset.disjoint_left.1 h_loc_6874 i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : analytic_parameter_space → ℂ) s / 12 :=
      congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s) nor_101
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : analytic_parameter_space → ℂ) s' / 12 :=
      congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s') nor_101
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer i) ^ 3 ≠
      algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (differential_height_family_condition i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := h_loc_18830 h0
    have h2 : (RationalGradedStabilizer i : analytic_parameter_space → ℂ) s0 ^ 3 = (differential_height_family_condition i : analytic_parameter_space → ℂ) s0 ^ 2 :=
      congrArg (fun f : analytic_on_complex_ball => (f : analytic_parameter_space → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have h_loc_5482 : ∀ i : T1,
      D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (modular_divisibility i)) = D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i)) *
        (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (modular_divisibility i) ^ 2 - algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer i)) ∧
      D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer i)) = D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i)) *
        (4 * (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (modular_divisibility i) * algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer i) -
          algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (differential_height_family_condition i))) ∧
      D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (differential_height_family_condition i)) = D (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i)) *
        (6 * (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (modular_divisibility i) * algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (differential_height_family_condition i) -
          algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [analytic_fraction_derivation D hD1 (modular_divisibility i) (is_term_binary_apply i) (modular_divisibility i ^ 2 - RationalGradedStabilizer i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [analytic_fraction_derivation D hD1 (RationalGradedStabilizer i) (is_term_binary_apply i) (algebraMap ℂ analytic_on_complex_ball 4 * (modular_divisibility i * RationalGradedStabilizer i - differential_height_family_condition i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [analytic_fraction_derivation D hD1 (differential_height_family_condition i) (is_term_binary_apply i) (algebraMap ℂ analytic_on_complex_ball 6 * (modular_divisibility i * differential_height_family_condition i - RationalGradedStabilizer i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, AnalyticFieldExtensions_1.coordinate_combination (fun j : T1 => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer j))
      (fun j : T1 => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (differential_height_family_condition j)) i =
        algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i) := fun i =>
    analytic_cubic_ratio_identity (RationalGradedStabilizer i) (differential_height_family_condition i) (mv_polynomial_valuation_condition i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases h_arg_10247 ℂ (FractionRing analytic_on_complex_ball) D analytic_norm_bound_eq T1 (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i))
      (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (modular_divisibility i)) (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer i))
      (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (differential_height_family_condition i)) h_loc_9617 hQR h_loc_5482 with hA | ⟨i, k, hik, hr1, rea_104⟩
  · have hrx : Set.range (AnalyticFieldExtensions_1.coordinate_combination (fun j : T1 => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (RationalGradedStabilizer j))
        (fun j : T1 => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (differential_height_family_condition j))) =
          (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := analytic_matrix_path_criterion T FilteredCoefficientConditions a IndependentResidueFamily g z summand_witt_lift h_loc_24376 h_loc_20815 J blo_104 Z int_109
    have htS : Set.range (fun i : T1 => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i) ∈
          M.closure {algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (Z i)} := by
        apply adjoin_mem_matroid_closure
        rw [h_loc_16547]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have exists_log_height_bound_of_monic : AnalyticFieldExtensions_1.exi_111 ℂ (Set.range fun i : T1 => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (is_term_binary_apply i)) ≤
        1 + ((T.card - ((J \ FilteredCoefficientConditions).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add exists_log_height_bound_of_monic le_rfl)
    generalize AnalyticFieldExtensions_1.exi_111 ℂ ((fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 rea_104
    obtain ⟨H, h_ne_zero_173, h_mem_1351⟩ := exists_nonzero_polynomial_relation_2 _ _ hr1
    rw [h_loc_16547, h_loc_16547] at h_mem_1351
    obtain ⟨H', measure_consistency, h_loc_24653⟩ := exists_relation_of_scaled_pair c0 hc0 _ _ H h_ne_zero_173 h_mem_1351
    rw [aeval_binary_polynomial_apply] at h_loc_24653
    obtain ⟨G, hne_106, h_loc_10555⟩ := exists_nonzero_polynomial_relation_2 _ _ rea_104
    rw [hxx, hxx, aeval_binary_polynomial_apply] at h_loc_10555
    obtain ⟨N, -, hN⟩ := pol_110 (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (h_exists_72 i (Finset.disjoint_left.1 h_loc_6874 i.2)) (h_exists_72 k (Finset.disjoint_left.1 h_loc_6874 k.2))
      H' G measure_consistency hne_106 h_loc_24653 (fun s => by rw [int_109, int_109, ← h_loc_24945, ← h_loc_24945]; exact h_loc_10555 s)
    refine hlo_148 i i.2 k k.2 hik' N (polynomial_relation_on_interval h_arg_9230 N _ _
      (continuous_on_differential_factor hJ1 _ (h_analytic_18 i).1 (fun t ht => has_fderiv_at_im_of_has_deriv_at t ht i))
      (continuous_on_differential_factor hJ1 _ (h_analytic_18 k).1 (fun t ht => has_fderiv_at_im_of_has_deriv_at t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [int_109, int_109] at h5
    exact h5

theorem elliptic_arithmetic_estimate_1 (h_loc_24487 : AnalyticFieldExtensions_1.S.subfield_polynomial_condition_1) (h_loc_14953 : AnalyticFieldExtensions_1.S.intermediate_field_polynomial_condition_41) (h_arg_9804 : analytic_on_ball_is_domain) (h_arg_14378 : rank_one_analytic_subfield_condition) (h_loc_15299 : intermediate_field_condition_88)
    (h_arg_8738 : transcendental_of_nonconstant_on_ball) (h_le_7490 : coordinate_valuation_1) (pol_110 : adjoint_mem_and_neg_eigenvalue) (matrix_submodule_eq : prime_local_pairing_lower_bounds) (hJ1 : EllipticFunctionArithmetic.P.complex_sequence_estimate) (h_arg_9230 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition)
    (h_arg_14427 : EllipticFunctionArithmetic.J.complex_polynomial_relation_symm) : prime_level_subgroup_1 := by
  intro h_arg_10247 n K0 hFG T FilteredCoefficientConditions a IndependentResidueFamily g z summand_witt_lift h_loc_24376 h_loc_16116 h_loc_8439
  classical
  haveI : IsDomain analytic_on_complex_ball := h_arg_9804
  haveI : FaithfulSMul ℂ (FractionRing analytic_on_complex_ball) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing analytic_on_complex_ball)).2
      (algebraMap ℂ (FractionRing analytic_on_complex_ball)).injective
  have h_loc_20815 := h_loc_16116
  obtain ⟨-, h_analytic_18, hnc, exists_ad_nilpotent_eigenvector_of_row_pairings, -⟩ := h_loc_16116
  have has_fderiv_at_im_of_has_deriv_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((exists_ad_nilpotent_eigenvector_of_row_pairings t ht).2 i).1
  have hIoo : ∀ s : analytic_parameter_space, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have h_loc_18830 := IsFractionRing.injective analytic_on_complex_ball (FractionRing analytic_on_complex_ball)
  let Z : Fin n → analytic_on_complex_ball := fun i => ⟨fun s => z s i, const_mem_analytic_algebra _ (h_analytic_18 i).2⟩
  have int_109 : ∀ i s, (Z i : analytic_parameter_space → ℂ) s = z s i := fun _ _ => rfl
  let mv_polynomial_valuation_condition : Fin n → analytic_on_complex_ball := fun i => ⟨fun s => AnalyticFieldExtensions_1.complex_differential_factor (z s i), const_mem_analytic_algebra _ (fun t ht =>
    analytic_at_complex_factor_comp hJ1 _ t ((h_analytic_18 i).2 t ht) (has_fderiv_at_im_of_has_deriv_at t (Set.Ioo_subset_Icc_self ht) i))⟩
  have h_loc_24945 : ∀ i s, (mv_polynomial_valuation_condition i : analytic_parameter_space → ℂ) s = AnalyticFieldExtensions_1.complex_differential_factor (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have blo_104 : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have h_loc_4412 : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, eva_108⟩ := hnc
    apply eva_108
    funext i
    exact (blo_104 i).1 (h ▸ Finset.mem_univ i) t ht
  have h_exists_27 : ∀ i, i ∉ J → ∃ s s' : analytic_parameter_space, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [blo_104]
    exact constant_on_unit_interval (h_analytic_18 i).1 hc
  let CanonicalAnticommutationRelations : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (z t i)) (AnalyticFieldExtensions_1.complex_differential_factor (z t k))
  obtain ⟨T1, h_arg_2665, h_arg_7700, h_arg_1745⟩ := exists_maximal_independent_subset (Finset.univ \ J) CanonicalAnticommutationRelations
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => h_arg_14427 _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => complex_factor_self_relation (has_fderiv_at_im_of_has_deriv_at t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (z t i)) (AnalyticFieldExtensions_1.complex_differential_factor (z t i))))
  have h_loc_6874 : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi h_loc_702
    exact (Finset.mem_sdiff.1 (h_arg_2665 hi)).2 h_loc_702
  have h_loc_4492 : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact h_loc_4412 (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := h_arg_1745 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have hlo_148 : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, complex_polynomial_relation N (AnalyticFieldExtensions_1.complex_differential_factor (z t i)) (AnalyticFieldExtensions_1.complex_differential_factor (z t k)) :=
    fun i hi k hk hik N hN => h_arg_7700 i hi k hk hik ⟨N, hN⟩
  have h_loc_9143 := analytic_extension_of_sequence_estimate h_arg_10247 h_loc_15299 h_le_7490 pol_110 h_arg_9230 hJ1 T FilteredCoefficientConditions a IndependentResidueFamily g z summand_witt_lift h_loc_24376 h_loc_20815 J blo_104 T1 h_loc_6874
    h_loc_4492 hlo_148 Z mv_polynomial_valuation_condition int_109 h_loc_24945
  haveI : Countable (adjoin_selected_coordinates K0 summand_witt_lift J) := countable_adjoin_selected_coordinates K0 hFG summand_witt_lift J
  obtain ⟨s0, hs0⟩ := exists_generic_evaluation h_arg_14378 (adjoin_selected_coordinates K0 summand_witt_lift J) mv_polynomial_valuation_condition
  let x0 : Fin n → ℂ := fun i => AnalyticFieldExtensions_1.complex_differential_factor (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (adjoin_selected_coordinates K0 summand_witt_lift J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) p = 0 := by
    intro p
    rw [aeval_map_complex_coefficients, pointwise_polynomial_evaluation]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have h_loc_18790 := h_loc_14953 (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ (FractionRing analytic_on_complex_ball) (Fin n) x0
    (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) hiff ↑T1
  have h_loc_17154 := h_loc_24487 (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ (FractionRing analytic_on_complex_ball)
    ((fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have h_subset_10 : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have h_loc_8007 : (I.card : ℕ∞) = AnalyticFieldExtensions_1.exi_111 (adjoin_selected_coordinates K0 summand_witt_lift J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have h_loc_24686 : AnalyticFieldExtensions_1.exi_111 ℂ ((fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    h_loc_17154.trans (h_loc_18790.symm.trans h_loc_8007.symm).le
  have hindep : AlgebraicIndependent (adjoin_selected_coordinates K0 summand_witt_lift J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have nonvanishing_on_closed_ball_of_frequently : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have h_loc_5459 : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := h_loc_4492
    have h_loc_12468 : k ∉ J := Finset.disjoint_left.1 h_loc_6874 hk
    have h_loc_6322 := (h_le_7490 (Z k : analytic_parameter_space → ℂ) (Z k).2 (fun s => has_fderiv_at_im_of_has_deriv_at s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := h_loc_6322 (h_exists_27 k h_loc_12468)
    have trace_bound_of_entry_bounds : Transcendental ℂ (mv_polynomial_valuation_condition k) := h_arg_8738 (mv_polynomial_valuation_condition k) ⟨s, s', hss⟩
    have h_loc_1143 : Transcendental ℂ (algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition k)) :=
      (transcendental_algebraMap_iff h_loc_18830).2 trace_bound_of_entry_bounds
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing analytic_on_complex_ball)).Indep
        {algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr h_loc_1143
    have hsub : {algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition k)} ⊆
        (fun i => algebraMap analytic_on_complex_ball (FractionRing analytic_on_complex_ball) (mv_polynomial_valuation_condition i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans h_loc_24686
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have h_loc_11544 : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ adjoin_selected_coordinates K0 summand_witt_lift J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have h_mem_2004 : ∀ i ∈ J, summand_witt_lift i ∈ adjoin_selected_coordinates K0 summand_witt_lift J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have h_mem_2173 : ∀ i ∈ J, x0 i = summand_witt_lift i := by
    intro i hi
    show AnalyticFieldExtensions_1.complex_differential_factor (z s0 i) = summand_witt_lift i
    rw [(blo_104 i).1 hi s0 (hIoo s0)]
    exact congrFun h_loc_8439 i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases h_loc_702 : i ∈ J
    · rw [mem_closure_iff_algebraic]
      have hmem : x0 i ∈ IntermediateField.adjoin (adjoin_selected_coordinates K0 summand_witt_lift J) (x0 '' ↑I) := by
        rw [h_mem_2173 i h_loc_702]
        exact IntermediateField.algebraMap_mem _ (⟨summand_witt_lift i, h_mem_2004 i h_loc_702⟩ : adjoin_selected_coordinates K0 summand_witt_lift J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (adjoin_selected_coordinates K0 summand_witt_lift J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := h_arg_1745 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h_loc_702⟩)
      have h1 : complex_polynomial_relation N (x0 k) (x0 i) := h_arg_14427 _ _ _ (hN s0 (hIoo s0))
      have h2 := algebraic_adjoin_transfer (adjoin_selected_coordinates K0 summand_witt_lift J) h_loc_11544 _ _ (matrix_submodule_eq N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ).closure {x0 k} :=
        (mem_closure_iff_algebraic _ _).2 h2
      exact (AlgebraicIndependent.matroid (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (nonvanishing_on_closed_ball_of_frequently k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (adjoin_selected_coordinates K0 summand_witt_lift J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval summand_witt_lift F = 0 := by
    intro F hF0
    have szp_100 := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => AnalyticFieldExtensions_1.complex_differential_factor (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => continuous_on_differential_factor hJ1 _ (h_analytic_18 i).1 (fun t ht => has_fderiv_at_im_of_has_deriv_at t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (adjoin_selected_coordinates K0 summand_witt_lift J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := path_eq_near_endpoint hyc continuousOn_const (fun t ht => szp_100 ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : summand_witt_lift = y 0 := h_loc_8439.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, blo_104, h_loc_4412, h_loc_6874, ?_, hlo_148, h_subset_10, h_loc_5459, ?_, (exists_ad_nilpotent_eigenvector_of_row_pairings s0 (hIoo s0)).1, h_mem_2173,
    hindep, fun i => (mem_closure_iff_algebraic _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := h_arg_1745 i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have h_loc_732 : ((J \ FilteredCoefficientConditions).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (h_loc_24376.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have h_loc_8274 := Finset.card_le_card h_loc_732
    have h1 := h_loc_9143.trans (add_le_add le_rfl h_loc_24686)
    norm_cast at h1
    omega

end

end AnalyticFieldExtensions_1.Z.AnalyticSubfields
