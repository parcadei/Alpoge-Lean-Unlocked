module
public import P.ChartPolynomialSubmodule_M70841
public import P.ProjectivePolynomialConditionHolds_M02264
public import P.CoboundaryPreservesTwistAndRaisesDegre_M17331
public import P.FiniteRingFamilyCriterion_M27269
public import Mathlib.Algebra.DirectSum.Module

public section

noncomputable section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial GradedFreeComplex

variable {ι B : Type u} [CommRing B]

private lemma exists_support_of_mem_coeff_support {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (polynomial_ring_hom ι B p).coeff.support) : ∃ e ∈ p.support, exponent_to_int ι e = a := by
  classical
  simpa [polynomial_ring_hom] using Finsupp.mapDomain_support ha

private lemma polynomial_image_supported (J : Finset ι) (p : MvPolynomial ι B) :
    supported_on_variables J (polynomial_ring_hom ι B p) := by
  intro a ha i _
  obtain ⟨e, -, rfl⟩ := exists_support_of_mem_coeff_support ha
  simp [exponent_to_int]

private lemma supported_on_variables_zero (J : Finset ι) : supported_on_variables J (0 : polynomial_algebra_2 ι B) := by
  intro a ha
  simp at ha

private lemma zero_homogeneous [Fintype ι] (d : ℤ) :
    is_homogeneous_degree d (0 : polynomial_algebra_2 ι B) := by
  intro a ha
  simp at ha

private lemma exponent_to_int_injective : Function.Injective (exponent_to_int ι) := by
  intro e e' h
  ext i
  simpa [exponent_to_int] using congrFun h i

private lemma polynomial_ring_hom_injective : Function.Injective (polynomial_ring_hom ι B) :=
  AddMonoidAlgebra.mapDomain_injective exponent_to_int_injective

private lemma exists_polynomial_of_nonneg_support [Finite ι] {g : polynomial_algebra_2 ι B} (hg : supported_on_variables ∅ g) :
    ∃ p, polynomial_ring_hom ι B p = g := by
  refine ⟨AddMonoidAlgebra.comapDomain _ exponent_to_int_injective g,
    AddMonoidAlgebra.mapDomain_comapDomain ?_ _⟩
  intro a ha
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [exponent_to_int, hg a ha i (Finset.notMem_empty i)]

private lemma homogeneous_iff_mem_graded_piece [Fintype ι] (p : MvPolynomial ι B) (d : ℤ) :
    is_homogeneous_degree d (polynomial_ring_hom ι B p) ↔
      p ∈ if 0 ≤ d then homogeneousSubmodule ι B d.toNat else ⊥ := by
  classical
  have hsupp : (polynomial_ring_hom ι B p).coeff.support = p.support.image (exponent_to_int ι) :=
    Finsupp.mapDomain_support_of_injective exponent_to_int_injective _
  have hsum (e : ι →₀ ℕ) : ∑ i, exponent_to_int ι e i = (e.degree : ℤ) := by
    simp [exponent_to_int, Finsupp.degree_eq_sum]
  have exists_weighted_homogeneous_monic_relation (e : ι →₀ ℕ) : e.degree = Finsupp.weight 1 e := by
    rw [Finsupp.degree_eq_weight_one]
    rfl
  simp only [is_homogeneous_degree, hsupp, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hsum]
  split_ifs with hd
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h e (mem_support_iff.2 he)
      rw [← exists_weighted_homogeneous_monic_relation]
      omega
    · have := h (mem_support_iff.1 he)
      rw [← exists_weighted_homogeneous_monic_relation] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h => ?_, fun h e he => ?_⟩
    · by_contra hp
      obtain ⟨e, he⟩ := support_nonempty.2 hp
      have := h e he
      omega
    · simp [h] at he

private def polynomial_family_linear_map (κ : Type*) : (κ → MvPolynomial ι B) →ₗ[B] κ → polynomial_algebra_2 ι B :=
  LinearMap.pi fun l =>
    AddMonoidAlgebra.mapDomainLinearMap B B (exponent_to_int ι) ∘ₗ LinearMap.proj l

private lemma polynomial_family_linear_map_apply {κ : Type*} (v : κ → MvPolynomial ι B) :
    polynomial_family_linear_map κ v = fun l => polynomial_ring_hom ι B (v l) :=
  rfl

private lemma coeff_eq_zero_of_card_ne {κ : Type*} {n : ℕ} {c : Finset ι → κ → polynomial_algebra_2 ι B}
    (hc : FixedSupportCoefficients n c) {J : Finset ι} (blo_104 : J.card ≠ n) : c J = 0 :=
  by_contra fun h => blo_104 (hc.card_eq J h)

private lemma fixed_support_eq_zero_of_card_lt [Fintype ι] {κ : Type*} {n : ℕ}
    {c : Finset ι → κ → polynomial_algebra_2 ι B} (hc : FixedSupportCoefficients n c) (hn : Fintype.card ι < n) :
    c = 0 :=
  funext fun J => coeff_eq_zero_of_card_ne hc fun h => by
    have := Finset.card_le_univ J
    omega

private def alternating_face_sum_linear_map [LinearOrder ι] (M : Type*) [AddCommGroup M] [Module B M] :
    (Finset ι → M) →ₗ[B] Finset ι → M where
  toFun := alternating_face_sum
  map_add' c c' := by
    ext J
    simp [alternating_face_sum, Finset.sum_add_distrib]
  map_smul' b c := by
    ext J
    simp [alternating_face_sum, Finset.smul_sum, smul_comm b]

private lemma alternating_face_sum_single_empty [LinearOrder ι] {M : Type*} [AddCommGroup M] (w : M)
    (J : Finset ι) : alternating_face_sum (Pi.single ∅ w) J = if J.card = 1 then w else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    simp [alternating_face_sum, Finset.filter_singleton]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro he
    have h₁ := Finset.card_erase_of_mem hj
    have h₂ := Finset.card_pos.2 ⟨j, hj⟩
    rw [he, Finset.card_empty] at h₁
    omega

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

private def coordinate_family_linear_map : (Finset ι → Fin (C.rank 1) → polynomial_algebra_2 ι B) →ₗ[B]
    Finset ι → Fin (C.rank 0) → polynomial_algebra_2 ι B :=
  LinearMap.pi fun J =>
    ((Matrix.mulVecLin ((C.diff 0).map (polynomial_ring_hom ι B))).restrictScalars B) ∘ₗ LinearMap.proj J

private lemma matrix_eq_initial_boundary (e : Finset ι → Fin (C.rank 1) → polynomial_algebra_2 ι B) :
    C.coordinate_family_linear_map e = C.graded_boundary 0 e :=
  rfl

variable [Fintype ι]

private lemma mem_iff_supported_and_homogeneous {j : ℕ} {J : Finset ι} {d : ℤ}
    {v : Fin (C.rank j) → polynomial_algebra_2 ι B} :
    v ∈ C.chart_polynomial_submodule j J d ↔ ∀ l, supported_on_variables J (v l) ∧ is_homogeneous_degree (d - C.twist j l) (v l) :=
  Iff.rfl

private def polynomial_coordinate_module (j n : ℕ) (m : ℤ) :
    Submodule B (Finset ι → Fin (C.rank j) → polynomial_algebra_2 ι B) :=
  Submodule.pi Set.univ fun J => if J.card = n then C.chart_polynomial_submodule j J m else ⊥

variable {C} in
private lemma exists_weighted_coefficient {j n : ℕ} {m : ℤ}
    {c : Finset ι → Fin (C.rank j) → polynomial_algebra_2 ι B} :
    c ∈ C.polynomial_coordinate_module j n m ↔ FixedSupportCoefficients n c ∧ weighted_coefficient_condition (C.polynomial_bound_of_radial_contraction j m) c := by
  simp only [polynomial_coordinate_module, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨⟨fun J blo_104 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;> have hc := h J <;>
      split_ifs at hc with hn
    · exact hn
    · exact absurd ((Submodule.mem_bot B).1 hc) blo_104
    · exact (C.mem_iff_supported_and_homogeneous.1 hc l).1
    · simpa [(Submodule.mem_bot B).1 hc] using supported_on_variables_zero J
    · exact (C.mem_iff_supported_and_homogeneous.1 hc l).2
    · simpa [(Submodule.mem_bot B).1 hc] using zero_homogeneous _
  · rintro ⟨hc, hh⟩ J
    split_ifs with hn
    · exact fun l => ⟨hc.supported_on_of_depends_on J l, hh J l⟩
    · exact (Submodule.mem_bot B).2 (coeff_eq_zero_of_card_ne hc hn)

private def graded_relation_submodule (n : ℕ) (m : ℤ) : Submodule B (C.polynomial_coordinate_module 0 n m) :=
  ((C.polynomial_coordinate_module 1 n m).map C.coordinate_family_linear_map).comap (C.polynomial_coordinate_module 0 n m).subtype

private abbrev graded_polynomial_component (n : ℕ) (m : ℤ) : Type u :=
  C.polynomial_coordinate_module 0 n m ⧸ C.graded_relation_submodule n m

variable {C} in
private lemma subsingleton_above_card {m : ℤ} {p : ℕ} (hp : Fintype.card ι < p) :
    Subsingleton (C.graded_polynomial_component p m) := by
  have : Subsingleton (C.polynomial_coordinate_module 0 p m) := ⟨fun x y => Subtype.ext <| by
    rw [fixed_support_eq_zero_of_card_lt (exists_weighted_coefficient.1 x.2).1 hp,
      fixed_support_eq_zero_of_card_lt (exists_weighted_coefficient.1 y.2).1 hp]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

private def differential_expression (n : ℕ) (m : ℤ) (J : {J : Finset ι // J.card = n}) :
    C.polynomial_coordinate_module 0 n m →ₗ[B] C.chart_polynomial_submodule 0 J.1 m :=
  ((LinearMap.proj J.1).comp (C.polynomial_coordinate_module 0 n m).subtype).codRestrict _ fun c => by
    have := Submodule.mem_pi.1 c.2 J.1 (Set.mem_univ _)
    split_ifs at this with h
    · exact this
    · exact absurd J.2 h

private def fixed_card_component_map (n : ℕ) (m : ℤ) :
    C.polynomial_coordinate_module 0 n m →ₗ[B] (J : {J : Finset ι // J.card = n}) → C.graded_component J.1 m :=
  LinearMap.pi fun J => (Submodule.mkQ _) ∘ₗ C.differential_expression n m J

private lemma quotient_map_surjective (n : ℕ) (m : ℤ) : Function.Surjective (C.fixed_card_component_map n m) := by
  classical
  intro g
  choose r hr using fun J => Submodule.mkQ_surjective _ (g J)
  have hmem : (fun K => if h : K.card = n then (r ⟨K, h⟩ : Fin (C.rank 0) → polynomial_algebra_2 ι B)
      else 0) ∈ C.polynomial_coordinate_module 0 n m := by
    refine Submodule.mem_pi.2 fun K _ => ?_
    dsimp only
    split_ifs with h
    · exact (r ⟨K, h⟩).2
    · exact zero_mem _
  refine ⟨⟨_, hmem⟩, funext fun J => ?_⟩
  rw [← hr J]
  simp only [fixed_card_component_map, LinearMap.pi_apply, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp only [differential_expression, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply]
  split_ifs with h
  · rfl
  · exact absurd J.2 h

private lemma ker_quotient_map (n : ℕ) (m : ℤ) :
    LinearMap.ker (C.fixed_card_component_map n m) = C.graded_relation_submodule n m := by
  classical
  ext ⟨c, hc⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have blo_104 : ∀ J : {J : Finset ι // J.card = n}, ∃ u ∈ C.chart_polynomial_submodule 1 J.1 m,
        ((C.diff 0).map (polynomial_ring_hom ι B)).mulVec u = c J.1 := by
      intro J
      have := congrFun h J
      simp only [fixed_card_component_map, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.mem_map] at this
      exact this
    choose u hu huc using blo_104
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨fun K => if h : K.card = n then u ⟨K, h⟩ else 0, ?_, funext fun K => ?_⟩)
    · refine Submodule.mem_pi.2 fun K _ => ?_
      split_ifs with h
      · exact hu _
      · exact zero_mem _
    · rw [matrix_eq_initial_boundary, graded_boundary]
      split_ifs with h
      · exact huc ⟨K, h⟩
      · simp [coeff_eq_zero_of_card_ne (exists_weighted_coefficient.1 hc).1 h]
  · intro h
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 h)
    funext J
    simp only [fixed_card_component_map, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨e J.1, ?_, ?_⟩
    · have := Submodule.mem_pi.1 he J.1 (Set.mem_univ _)
      split_ifs at this with h'
      · exact this
      · exact absurd J.2 h'
    · exact congrFun hce J.1

variable {C}

private lemma flat_of_flat_faces {m : ℤ}
    (h_ne_zero_1281 : ∀ J : Finset ι, J.Nonempty → Module.Flat B (C.graded_component J m)) {p : ℕ}
    (hp : 1 ≤ p) : Module.Flat B (C.graded_polynomial_component p m) := by
  classical
  have (J : {J : Finset ι // J.card = p}) : Module.Flat B (C.graded_component J.1 m) :=
    h_ne_zero_1281 J.1 (Finset.card_pos.1 (by rw [J.2]; omega))
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ (C.ker_quotient_map p m).symm).trans
      ((C.fixed_card_component_map p m).quotKerEquivOfSurjective (C.quotient_map_surjective p m))).trans
      (DirectSum.linearEquivFunOnFintype B _ _).symm)

variable (C)

variable [LinearOrder ι]

private lemma alternating_face_sum_mem {j n : ℕ} {m : ℤ} {c : Finset ι → Fin (C.rank j) → polynomial_algebra_2 ι B}
    (hc : c ∈ C.polynomial_coordinate_module j n m) : alternating_face_sum c ∈ C.polynomial_coordinate_module j (n + 1) m := by
  rw [exists_weighted_coefficient] at hc ⊢
  have h := coboundary_preserves_twist_and_raises_degree ι B _ n (C.polynomial_bound_of_radial_contraction j m) c
  exact ⟨h.1 hc.1, h.2 hc.2⟩

private def graded_degree_raising_map (n : ℕ) (m : ℤ) :
    C.polynomial_coordinate_module 0 n m →ₗ[B] C.polynomial_coordinate_module 0 (n + 1) m :=
  (alternating_face_sum_linear_map _).restrict fun _ hc => C.alternating_face_sum_mem hc

private def graded_successor_map (n : ℕ) (m : ℤ) : C.graded_polynomial_component n m →ₗ[B] C.graded_polynomial_component (n + 1) m :=
  (C.graded_relation_submodule n m).mapQ (C.graded_relation_submodule (n + 1) m) (C.graded_degree_raising_map n m) fun x hx => by
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨alternating_face_sum e, C.alternating_face_sum_mem he, ?_⟩)
    rw [matrix_eq_initial_boundary, (finite_ring_family_criterion ι B C 0).1, ← matrix_eq_initial_boundary, hce]
    rfl

variable {C}

private lemma cocycle_mem_of_boundary {m : ℤ} (h₀ : C.integer_degree_condition 0 0 m)
    {c : Finset ι → Fin (C.rank 0) → polynomial_algebra_2 ι B} (hc : c ∈ C.polynomial_coordinate_module 0 0 m)
    {e : Finset ι → Fin (C.rank 1) → polynomial_algebra_2 ι B} (he : FixedSupportCoefficients 1 e)
    (hce : alternating_face_sum c = C.graded_boundary 0 e) : c ∈ (C.polynomial_coordinate_module 1 0 m).map C.coordinate_family_linear_map := by
  rw [exists_weighted_coefficient] at hc
  obtain ⟨b, f, -, -, hf, hfh, h_arg_13954⟩ := h₀ c e hc.1 hc.2 he hce
  refine Submodule.mem_map.2 ⟨f, exists_weighted_coefficient.2 ⟨hf, hfh⟩, funext fun J => ?_⟩
  rcases eq_or_ne J ∅ with rfl | blo_104
  · rw [h_arg_13954]
    simp [alternating_face_sum, matrix_eq_initial_boundary]
  · have hJ' : J.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 blo_104)
    rw [matrix_eq_initial_boundary, coeff_eq_zero_of_card_ne hc.1 hJ']
    simp [graded_boundary, coeff_eq_zero_of_card_ne hf hJ']

private lemma initial_differential_injective {m : ℤ} (h₀ : C.integer_degree_condition 0 0 m) :
    Function.Injective (C.graded_successor_map 0 m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, graded_successor_map, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.2
    (cocycle_mem_of_boundary h₀ hc (exists_weighted_coefficient.1 he).1 hce.symm)

private lemma range_eq_ker_next {m : ℤ} (hex : ∀ n ≤ Fintype.card ι, C.integer_degree_condition 0 n m)
    (p : ℕ) : LinearMap.range (C.graded_successor_map p m) = LinearMap.ker (C.graded_successor_map (p + 1) m) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    simp only [LinearMap.mem_ker, Submodule.mkQ_apply, graded_successor_map, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have h : C.graded_degree_raising_map (p + 1) m (C.graded_degree_raising_map p m ⟨c, hc⟩) = 0 :=
      Subtype.ext (projective_polynomial_condition_holds ι _ c)
    rw [h]
    exact zero_mem _
  · intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, graded_successor_map, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨e, he, hce⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx)
    have hc' := exists_weighted_coefficient.1 hc
    by_cases hp : p + 1 ≤ Fintype.card ι
    · obtain ⟨b, f, hb, h_loc_13085, hf, hfh, h_arg_13954⟩ :=
        hex (p + 1) hp c e hc'.1 hc'.2 (exists_weighted_coefficient.1 he).1 hce.symm
      refine ⟨Submodule.Quotient.mk ⟨b, exists_weighted_coefficient.2 ⟨hb, h_loc_13085⟩⟩, ?_⟩
      rw [graded_successor_map, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine Submodule.mem_comap.2 (Submodule.mem_map.2
        ⟨-f, neg_mem (exists_weighted_coefficient.2 ⟨hf, hfh⟩), ?_⟩)
      change C.coordinate_family_linear_map (-f) = alternating_face_sum b - c
      rw [map_neg, matrix_eq_initial_boundary, h_arg_13954]
      abel
    · obtain rfl : c = 0 := fixed_support_eq_zero_of_card_lt hc'.1 (by omega)
      refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact zero_mem _


variable (C) in
private def degree_zero_submodule_map (m : ℤ) : C.local_sq_error_cutoff_estimate 0 m →ₗ[B] C.polynomial_coordinate_module 0 0 m :=
  (LinearMap.single B (fun _ : Finset ι => Fin (C.rank 0) → polynomial_algebra_2 ι B) ∅ ∘ₗ
    polynomial_family_linear_map _ ∘ₗ (C.local_sq_error_cutoff_estimate 0 m).subtype).codRestrict _ fun v => by
    refine exists_weighted_coefficient.2 ⟨⟨fun J blo_104 => ?_, fun J l => ?_⟩, fun J l => ?_⟩ <;>
      rcases eq_or_ne J ∅ with rfl | hJ'
    · rfl
    · simp [hJ'] at blo_104
    · simpa [polynomial_family_linear_map_apply] using polynomial_image_supported ∅ (v.1 l)
    · simpa [hJ'] using supported_on_variables_zero J
    · simpa [polynomial_family_linear_map_apply, GradedFreeComplex.polynomial_bound_of_radial_contraction] using
        (homogeneous_iff_mem_graded_piece _ _).2 (Submodule.mem_pi.1 v.2 l (Set.mem_univ _))
    · simpa [hJ'] using zero_homogeneous _

private lemma polynomial_family_eq_single_empty {m : ℤ} (v : C.local_sq_error_cutoff_estimate 0 m) :
    (C.degree_zero_submodule_map m v : Finset ι → Fin (C.rank 0) → polynomial_algebra_2 ι B) =
      Pi.single ∅ fun l => polynomial_ring_hom ι B (v.1 l) :=
  rfl

variable (C) in
private def degree_zero_polynomial_map (m : ℤ) : C.local_sq_error_cutoff_estimate 0 m →ₗ[B] C.graded_polynomial_component 0 m :=
  (C.graded_relation_submodule 0 m).mkQ ∘ₗ C.degree_zero_submodule_map m

private lemma coordinate_projection_surjective {m : ℤ} :
    Function.Surjective (C.degree_zero_polynomial_map m) := by
  intro x
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  have hc' := exists_weighted_coefficient.1 hc
  choose p hp using fun l => exists_polynomial_of_nonneg_support (hc'.1.supported_on_of_depends_on ∅ l)
  have wed_100 : p ∈ C.local_sq_error_cutoff_estimate 0 m := Submodule.mem_pi.2 fun l _ =>
    (homogeneous_iff_mem_graded_piece _ _).1 (by rw [hp]; exact hc'.2 ∅ l)
  refine ⟨⟨p, wed_100⟩, ?_⟩
  change (C.graded_relation_submodule 0 m).mkQ (C.degree_zero_submodule_map m ⟨p, wed_100⟩) = _
  congr 1
  apply Subtype.ext
  funext J
  rw [polynomial_family_eq_single_empty]
  rcases eq_or_ne J ∅ with rfl | blo_104
  · rw [Pi.single_eq_same]
    exact funext hp
  · rw [Pi.single_eq_of_ne blo_104]
    exact (coeff_eq_zero_of_card_ne hc'.1
      (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 blo_104))).symm

private lemma ker_initial_differential {m : ℤ} (h₀ : C.integer_degree_condition 0 0 m) :
    LinearMap.ker (C.degree_zero_polynomial_map m) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.local_sq_error_cutoff_estimate 0 m).subtype := by
  ext v
  rw [LinearMap.mem_ker, degree_zero_polynomial_map, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, graded_relation_submodule, Submodule.mem_comap, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := Submodule.mem_map.1 h
    have hf' := exists_weighted_coefficient.1 hf
    choose u hu using fun l => exists_polynomial_of_nonneg_support (hf'.1.supported_on_of_depends_on ∅ l)
    have hfu : f ∅ = fun l => polynomial_ring_hom ι B (u l) := funext fun l => (hu l).symm
    refine ⟨u, funext fun k => polynomial_ring_hom_injective ?_⟩
    have := congrFun (congrFun hfv ∅) k
    rw [polynomial_family_eq_single_empty, Pi.single_eq_same, matrix_eq_initial_boundary, graded_boundary, hfu] at this
    rw [← this]
    simp [RingHom.map_mulVec, Function.comp_def]
  · rintro ⟨u, hu⟩
    refine cocycle_mem_of_boundary h₀ (C.degree_zero_submodule_map m v).2
      (e := fun J => if J.card = 1 then fun l => polynomial_ring_hom ι B (u l) else 0)
      ⟨fun J blo_104 => ?_, fun J l => ?_⟩ ?_
    · by_contra h
      simp [h] at blo_104
    · split_ifs
      · exact polynomial_image_supported J (u l)
      · exact supported_on_variables_zero J
    · funext J
      rw [polynomial_family_eq_single_empty, alternating_face_sum_single_empty, graded_boundary]
      split_ifs
      · funext k
        rw [← hu]
        simp [RingHom.map_mulVec, Function.comp_def]
      · simp

private def degree_zero_linear_equiv {m : ℤ} (h₀ : C.integer_degree_condition 0 0 m) : C.eventually_filtration_succ_eq m ≃ₗ[B] C.graded_polynomial_component 0 m :=
  (Submodule.quotEquivOfEq _ _ (ker_initial_differential h₀).symm).trans
    ((C.degree_zero_polynomial_map m).quotKerEquivOfSurjective coordinate_projection_surjective)

end GradedFreeComplex

theorem graded_polynomial_property_2 : polynomial_localization_condition := by
  intro exists_chain_preimage ι B _ _ _ _ C m hex h_ne_zero_1281
  have h₀ := hex 0 (Nat.zero_le _)
  have : Module.Flat B (C.graded_polynomial_component 0 m) :=
    exists_chain_preimage B (fun p => C.graded_polynomial_component p m) (fun p => C.graded_successor_map p m) (Fintype.card ι)
      (initial_differential_injective h₀) (range_eq_ker_next hex)
      (fun _ hp => subsingleton_above_card hp) (fun _ hp => flat_of_flat_faces h_ne_zero_1281 hp)
  exact Module.Flat.of_linearEquiv (degree_zero_linear_equiv h₀)

end w_arith.AbelianHeights_1.curve_open_pair_data


