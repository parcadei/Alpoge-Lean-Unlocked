module
public import P.ReconstructionMatrixData_M46326

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion

open MvPolynomial valuation_level_condition

namespace cone_indexed_coordinates

structure WeightedConePolynomialConditions {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {k : Type} [Field k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (p b : ℕ) (ω : k) (P : 𝓗.LabeledAffineCoefficients k) : Prop where
  weight : ∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.weighted_norm_mul_le (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.weighted_norm_mul_le (p * 𝒞.k₁ + b)
  exists_bihomogeneous_coordinates : ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.parameter_solution_condition x →
    aeval x root = algebraMap k S ω → P.FrobeniusEulerRelations p x
  rank : ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.parameter_solution_condition x → aeval x root = ω → ∀ f E₀,
    aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ, LinearIndependent k fun j l => P.value_1 x ξ l f (E₀ j)

private theorem compare_local_sections_zero (p : ℕ) {K : Type} [CommRing K] (a : K) : compare_local_sections p a 0 = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_Ioo.1 hi).2).ne', mul_zero, zero_mul]

section Part

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : SmoothHomogeneousPresentation k} {𝒜 : PolynomialReconstructionConditions 𝒮} (π : 𝒞.HomogeneousReductionMaps J 𝒜)

private theorem vanishes_on_projection_kernel {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (blo_104 : ∀ G ∈ J, aeval z G = 0) :
    ∀ G ∈ RingHom.ker π.projection_map, aeval z G = 0 := fun G hG => by
  rw [π.nonzero_condition] at hG
  refine (sup_le ?_ ?_ : 𝒞.I.map (map (Int.castRingHom k)) ⊔ J ≤ RingHom.ker (aeval z)) hG
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hz G hG
  · exact fun G hG => RingHom.mem_ker.mpr (blo_104 G hG)

private def ten_variable_degree_induction {A : Type} [CommRing A] [Algebra k A] (z : 𝒞.θ ⊕ 𝒞.η → A)
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (blo_104 : ∀ G ∈ J, aeval z G = 0) : 𝒮.Red →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (RingHom.ker π.projection_map) (aeval z) (vanishes_on_projection_kernel π hz blo_104)).comp
    (Ideal.quotientKerAlgEquivOfSurjective π.surjectivity_eq).symm.toAlgHom

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (blo_104 : ∀ G ∈ J, aeval z G = 0)

private theorem eval_projection_map (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    ten_variable_degree_induction π z hz blo_104 (π.projection_map G) = aeval z G := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective π.surjectivity_eq).symm (π.projection_map G) =
      Ideal.Quotient.mk _ G := (AlgEquiv.symm_apply_eq _).mpr rfl
  show Ideal.Quotient.liftₐ (RingHom.ker π.projection_map) (aeval z) (vanishes_on_projection_kernel π hz blo_104)
    ((Ideal.quotientKerAlgEquivOfSurjective π.surjectivity_eq).symm (π.projection_map G)) = _
  rw [h]
  rfl

private theorem eval_reduction_to_base (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ten_variable_degree_induction π z hz blo_104 (𝒮.red (π.toBase G)) = aeval z G := by
  rw [π.polynomial_witness, eval_projection_map, ← algebraMap_int_eq, aeval_map_algebraMap]

include hz blo_104 in
private theorem aeval_zero_of_not_mem_range {φ : 𝒞.Φ} (hφ : φ ∉ Set.range π.index) : aeval z (𝒞.W φ) = 0 := by
  have h := congrArg (ten_variable_degree_induction π z hz blo_104) (π.quotient_identity φ hφ)
  rwa [eval_projection_map, map_zero, ← algebraMap_int_eq, aeval_map_algebraMap] at h

private def base_relation_polynomial_1 (w : 𝒮.Base) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ :=
  Function.surjInv π.algebra_map_surjective w

private theorem to_base_section (w : 𝒮.Base) : π.toBase (base_relation_polynomial_1 π w) = w :=
  Function.surjInv_eq _ _

private theorem sub_mem_ideal_of_base_eq {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    (h : π.toBase G = π.toBase G') : G - G' ∈ 𝒞.I := by
  rw [← π.quotient_ker_eq, RingHom.mem_ker, map_sub, h, sub_self]

include hz in
private theorem derivation_eq_of_to_base_eq {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : ideal_derivation_condition p 𝒞.I z δ)
    {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (h : π.toBase G = π.toBase G') : δ G = δ G' := by
  have hH := sub_mem_ideal_of_base_eq π h
  have h1 := hδ.1.map_add G' (G - G')
  rw [show G' + (G - G') = G by ring, hδ.2 _ hH] at h1
  have h0 : aeval z (G - G') = 0 := hz _ hH
  rw [h1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, compare_local_sections_zero, mul_zero, add_zero,
    sub_zero]

private theorem derivation_reduction_compatibility {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : ideal_derivation_condition p 𝒞.I z δ) :
    FrobeniusDerivation p ((ten_variable_degree_induction π z hz blo_104 : 𝒮.Red →+* A).comp 𝒮.red) 1 fun w => δ (base_relation_polynomial_1 π w) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨G, rfl⟩ := π.algebra_map_surjective a
    obtain ⟨H, rfl⟩ := π.algebra_map_surjective b
    simp only [RingHom.comp_apply, RingHom.coe_coe, eval_reduction_to_base]
    rw [derivation_eq_of_to_base_eq π hz hδ (G := base_relation_polynomial_1 π _) (G' := G + H)
        (by rw [to_base_section, map_add]),
      derivation_eq_of_to_base_eq π hz hδ (to_base_section π _), derivation_eq_of_to_base_eq π hz hδ (to_base_section π _),
      hδ.1.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · obtain ⟨G, rfl⟩ := π.algebra_map_surjective a
    obtain ⟨H, rfl⟩ := π.algebra_map_surjective b
    simp only [RingHom.comp_apply, RingHom.coe_coe, eval_reduction_to_base]
    rw [derivation_eq_of_to_base_eq π hz hδ (G := base_relation_polynomial_1 π _) (G' := G * H)
        (by rw [to_base_section, map_mul]),
      derivation_eq_of_to_base_eq π hz hδ (to_base_section π _), derivation_eq_of_to_base_eq π hz hδ (to_base_section π _),
      hδ.1.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private def map_of_equiv_add_smul (z v : 𝒞.θ ⊕ 𝒞.η → A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : A :=
  ∑ l, v l * aeval z (pderiv l G)

private theorem map_equiv_add_smul_sub (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    map_of_equiv_add_smul z v (G - H) = map_of_equiv_add_smul z v G - map_of_equiv_add_smul z v H := by
  simp only [map_of_equiv_add_smul, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem map_equiv_add_smul_add (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    map_of_equiv_add_smul z v (G + H) = map_of_equiv_add_smul z v G + map_of_equiv_add_smul z v H := by
  simp only [map_of_equiv_add_smul, map_add, mul_add, Finset.sum_add_distrib]

private theorem matrix_product_eval_row (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    map_of_equiv_add_smul z v (G * H) = aeval z G * map_of_equiv_add_smul z v H + aeval z H * map_of_equiv_add_smul z v G := by
  simp only [map_of_equiv_add_smul, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

private theorem directional_map_variable (v : 𝒞.θ ⊕ 𝒞.η → A) (c : 𝒞.θ ⊕ 𝒞.η) : map_of_equiv_add_smul z v (X c) = v c := by
  simp [map_of_equiv_add_smul, pderiv_X, Pi.single_apply]

private def tangent_1 (v : 𝒞.θ ⊕ 𝒞.η → A) (wed_100 : ConePolynomialSystem.HomogeneousOppositeMap 𝒞 z v) : 𝒮.Base →+ A :=
  AddMonoidHom.mk' (fun w => map_of_equiv_add_smul z v (base_relation_polynomial_1 π w)) fun a b => by
    have key : ∀ {G G'}, π.toBase G = π.toBase G' → map_of_equiv_add_smul z v G = map_of_equiv_add_smul z v G' := fun h =>
      sub_eq_zero.mp (by rw [← map_equiv_add_smul_sub]; exact wed_100 _ (sub_mem_ideal_of_base_eq π h))
    rw [← map_equiv_add_smul_add]
    exact key (by rw [to_base_section, map_add, to_base_section, to_base_section])

private theorem tangent_to_base_eq (v : 𝒞.θ ⊕ 𝒞.η → A) (wed_100 : ConePolynomialSystem.HomogeneousOppositeMap 𝒞 z v)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : tangent_1 π v wed_100 (π.toBase G) = map_of_equiv_add_smul z v G :=
  sub_eq_zero.mp (by
    rw [show tangent_1 π v wed_100 (π.toBase G) = map_of_equiv_add_smul z v (base_relation_polynomial_1 π (π.toBase G)) from rfl,
      ← map_equiv_add_smul_sub]
    exact wed_100 _ (sub_mem_ideal_of_base_eq π (to_base_section π _)))

end Part

private theorem aeval_relation_eq_zero_1 {𝒞 : Cone} {k : Type} [Field k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.specialized_root_ideal root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.specialized_root_ideal root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

section Lift

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : SmoothHomogeneousPresentation k} {𝒜 : PolynomialReconstructionConditions 𝒮} (π : 𝒞.HomogeneousReductionMaps J 𝒜)

open Classical in
private def restrict_weight_four_form (d : ℕ) (c : 𝒮.Red) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  if hc : c ∈ 𝒮.grade d then (π.exists_auxiliary_of_orbit_approximation d c hc).choose else 0

private theorem weighted_homogeneous_lift_2 (d : ℕ) (c : 𝒮.Red) :
    (restrict_weight_four_form π d c).IsWeightedHomogeneous 𝒞.weighted_norm_mul_le d := by
  unfold restrict_weight_four_form
  split_ifs with hc
  · exact (π.exists_auxiliary_of_orbit_approximation d c hc).choose_spec.1
  · exact isWeightedHomogeneous_zero _ _ _

private theorem projection_lift_eq_self {d : ℕ} {c : 𝒮.Red} (hc : c ∈ 𝒮.grade d) :
    π.projection_map (restrict_weight_four_form π d c) = c := by
  unfold restrict_weight_four_form
  rw [dif_pos hc]
  exact (π.exists_auxiliary_of_orbit_approximation d c hc).choose_spec.2

variable {g : ℕ} {𝓗 : ConePolynomialSystem 𝒞 g} {ℒ : Type} {d₀ d₁ : ℕ} {P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red}
  {P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red}

variable (𝓗 d₀ d₁ P₀ P) in
open Classical in
private def labeled_affine_data : 𝓗.LabeledAffineCoefficients k where
  Label := ℒ
  const l φ e := if hφ : ∃ f, π.index f = φ then restrict_weight_four_form π d₀ (P₀ l hφ.choose e) else 0
  lin l φ e c := if hφ : ∃ f, π.index f = φ then
    ∑ i ∈ Finset.univ.filter (fun i => π.exists_marked_curve_family hφ.choose i = c), restrict_weight_four_form π d₁ (P l hφ.choose e i)
    else 0

private theorem lifted_family_const_index (l : (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E) :
    (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).const l (π.index f) e = restrict_weight_four_form π d₀ (P₀ l f e) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [labeled_affine_data, dif_pos h, hc]

private theorem lifted_family_coefficient_sum (l : (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (c : 𝒞.θ) :
    (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c =
      ∑ i ∈ Finset.univ.filter (fun i => π.exists_marked_curve_family f i = c), restrict_weight_four_form π d₁ (P l f e i) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [labeled_affine_data, dif_pos h, hc]

private theorem lifted_family_const_eq_zero {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) :
    (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).const l φ e = 0 := by
  simp only [labeled_affine_data, dif_neg hφ]

private theorem labeled_linear_part_eq_zero {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) (c : 𝒞.θ) :
    (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).lin l φ e c = 0 := by
  simp only [labeled_affine_data, dif_neg hφ]

private theorem label_value_zero {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ) (ξ : 𝒞.θ → A) (l : (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).Label)
    (e : 𝓗.E) :
    (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).value_1 z ξ l φ e = 0 := by
  simp [ConePolynomialSystem.LabeledAffineCoefficients.value_1, lifted_family_const_eq_zero π hφ, labeled_linear_part_eq_zero π hφ]

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (blo_104 : ∀ G ∈ J, aeval z G = 0)
  (hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade d₀) (hP : ∀ l f e i, P l f e i ∈ 𝒮.grade d₁)

include hP in
private theorem weighted_matrix_sum_linear (l : (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (F : 𝒞.θ → A) :
    ∑ c, aeval z ((labeled_affine_data π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c) * F c =
      ∑ i, ten_variable_degree_induction π z hz blo_104 (P l f e i) * F (π.exists_marked_curve_family f i) := by
  simp only [lifted_family_coefficient_sum, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (π.exists_marked_curve_family f)
    fun i => ten_variable_degree_induction π z hz blo_104 (P l f e i) * F (π.exists_marked_curve_family f i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, ← eval_projection_map π hz blo_104, projection_lift_eq_self π (hP l f e i)]

include hP₀ hP in
private theorem eval_labeled_coefficients (ξ : 𝒞.θ → A) (l : (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame)
    (e : 𝓗.E) :
    (labeled_affine_data π 𝓗 d₀ d₁ P₀ P).value_1 z ξ l (π.index f) e =
      ten_variable_degree_induction π z hz blo_104 (P₀ l f e) + ∑ i, ten_variable_degree_induction π z hz blo_104 (P l f e i) * ξ (π.exists_marked_curve_family f i) := by
  simp only [ConePolynomialSystem.LabeledAffineCoefficients.value_1]
  rw [weighted_matrix_sum_linear π hz blo_104 hP, lifted_family_const_index, ← eval_projection_map π hz blo_104,
    projection_lift_eq_self π (hP₀ l f e)]

end Lift

theorem homogeneous_reduction_degree_bound {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒞 : Cone}
    {𝒮 : SmoothHomogeneousPresentation k} {𝒜 : PolynomialReconstructionConditions 𝒮} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    {ω : k} {b : ℕ} (π : 𝒞.HomogeneousReductionMaps (𝒞.specialized_root_ideal root ω) 𝒜) (h : g = 𝒮.dim) {ℒ : Type}
    (P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red) (P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red)
    (hΔ : ∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) (hk : 𝒮.vanishing_1 = 𝒞.k₁)
    (hcol : prime_window_condition_2 𝒜 (𝓗.derivation_minor_term h π.toBase) p b P₀ P) :
    ∃ P' : 𝓗.LabeledAffineCoefficients k, WeightedConePolynomialConditions 𝓗 root p b ω P' := by
  subst h
  obtain ⟨hW, hC, hX, hF, hR⟩ := hcol
  have hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒞.k₁ + 1) + b) := fun l f e => by
    rw [← hk]; exact (hW l f e).1
  have hP : ∀ l f e i, P l f e i ∈ 𝒮.grade (p * 𝒞.k₁ + b) := fun l f e i => by
    rw [← hk]; exact (hW l f e).2.1 i
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ α, ∃ n : ℕ, (n : k) ≠ 0 ∧ 𝒞.Δ α = n • 𝓗.U α := fun α => by
    obtain ⟨n, hn, h⟩ := hΔ α
    exact ⟨n, (CharP.cast_eq_zero_iff k p n).not.mpr hn, h⟩
  refine ⟨labeled_affine_data π 𝓗 (p * (𝒞.k₁ + 1) + b) (p * 𝒞.k₁ + b) P₀ P, fun l φ e => ?_,
    fun S _ _ x hx scaled_root_bound => ?_, fun x hx scaled_root_bound φ E₀ eva_108 ξ => ?_⟩
  · by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      refine ⟨?_, fun c => ?_⟩
      · rw [lifted_family_const_index]; exact weighted_homogeneous_lift_2 π _ _
      · rw [lifted_family_coefficient_sum]
        exact IsWeightedHomogeneous.sum _ _ _ fun i _ => weighted_homogeneous_lift_2 π _ _
    · refine ⟨?_, fun c => ?_⟩
      · rw [lifted_family_const_eq_zero π hφ]; exact isWeightedHomogeneous_zero _ _ _
      · rw [labeled_linear_part_eq_zero π hφ]; exact isWeightedHomogeneous_zero _ _ _
  · have hJx := aeval_relation_eq_zero_1 scaled_root_bound
    have h_loc_10644 := eval_reduction_to_base π hx.1 hJx
    have hcov : 𝒜.field_coordinate_relations (ten_variable_degree_induction π x hx.1 hJx : 𝒮.Red →+* S) := by
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_exists_128⟩ := hn α
      refine π.covers S _ α ?_
      show IsUnit (ten_variable_degree_induction π x hx.1 hJx (𝒮.red _))
      rw [h_loc_10644, h_exists_128, map_nsmul, nsmul_eq_mul, ← map_natCast (algebraMap k S)]
      exact ((Ne.isUnit hn).map _).mul hα
    have h_loc_2086 : ∀ f, aeval x (𝒞.W (π.index f)) = ten_variable_degree_induction π x hx.1 hJx (𝒮.red (𝒮.jacobian f)) :=
      fun f => by rw [π.localized_derivation_coordinates, h_loc_10644]
    refine ⟨fun l φ e => ?_, fun δ hδ l φ φ' e => ?_, fun ξ l φ e E₀ => ?_,
      fun v wed_100 a φ E₀ hu adjoint_conjugate_bracket_coordinates h_loc_20426 l => ?_⟩
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        rw [weighted_matrix_sum_linear π hx.1 hJx hP l f e (fun c => x (.inl c) ^ p)]
        have := congrArg (ten_variable_degree_induction π x hx.1 hJx) (hW l f e).2.2
        simpa only [map_sum, map_mul, map_pow, map_zero, π.frame_eq, h_loc_10644, aeval_X] using this
      · simp [labeled_linear_part_eq_zero π hφ]
    · have prime_measure_eq_3 : ∀ G, δ (base_relation_polynomial_1 π (π.toBase G)) = δ G := fun G =>
        derivation_eq_of_to_base_eq π hx.1 hδ (to_base_section π _)
      by_cases hφ' : ∃ f', π.index f' = φ'
      · obtain ⟨f', rfl⟩ := hφ'
        by_cases hφ : ∃ f, π.index f = φ
        · obtain ⟨f, rfl⟩ := hφ
          have bounded_convex_lie_chart_laws := hX S _ _ hcov (derivation_reduction_compatibility π hx.1 hJx hδ) l f f' e
          simp only [RingHom.coe_coe, π.frame_eq, prime_measure_eq_3] at bounded_convex_lie_chart_laws
          rw [eval_labeled_coefficients π hx.1 hJx hP₀ hP, eval_labeled_coefficients π hx.1 hJx hP₀ hP, h_loc_2086, h_loc_2086]
          exact bounded_convex_lie_chart_laws
        · rw [label_value_zero π hφ, aeval_zero_of_not_mem_range π hx.1 hJx hφ, zero_pow hp0, zero_mul, mul_zero]
      · rw [label_value_zero π hφ', aeval_zero_of_not_mem_range π hx.1 hJx hφ', zero_pow hp0, zero_mul, mul_zero]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have h1 : aeval x (𝓗.D E₀) ^ p * ten_variable_degree_induction π x hx.1 hJx (P₀ l f e) =
            ∑ j, 𝓗.exists_torsion_scalar_translate x E₀ e j ^ p * ten_variable_degree_induction π x hx.1 hJx (P₀ l f (E₀ j)) := by
          have := congrArg (ten_variable_degree_induction π x hx.1 hJx) (hC l f e E₀).1
          simpa only [map_mul, map_pow, map_sum, ConePolynomialSystem.derivation_minor_term, Fin.cast_refl, Function.comp_id,
            h_loc_10644, ConePolynomialSystem.exists_torsion_scalar_translate] using this
        have h2 : ∀ i, aeval x (𝓗.D E₀) ^ p * ten_variable_degree_induction π x hx.1 hJx (P l f e i) =
            ∑ j, 𝓗.exists_torsion_scalar_translate x E₀ e j ^ p * ten_variable_degree_induction π x hx.1 hJx (P l f (E₀ j) i) := fun i => by
          have := congrArg (ten_variable_degree_induction π x hx.1 hJx) ((hC l f e E₀).2 i)
          simpa only [map_mul, map_pow, map_sum, ConePolynomialSystem.derivation_minor_term, Fin.cast_refl, Function.comp_id,
            h_loc_10644, ConePolynomialSystem.exists_torsion_scalar_translate] using this
        simp only [eval_labeled_coefficients π hx.1 hJx hP₀ hP, mul_add, Finset.sum_add_distrib]
        rw [h1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, h2 i]
      · simp [label_value_zero π hφ]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have hmul : ∀ a b, tangent_1 π v wed_100 (a * b) =
            (ten_variable_degree_induction π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red a) * tangent_1 π v wed_100 b +
              (ten_variable_degree_induction π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red b) * tangent_1 π v wed_100 a := by
          intro a b
          obtain ⟨G, rfl⟩ := π.algebra_map_surjective a
          obtain ⟨H, rfl⟩ := π.algebra_map_surjective b
          rw [← map_mul π.toBase G H, tangent_to_base_eq, tangent_to_base_eq, tangent_to_base_eq, matrix_product_eval_row]
          show _ = ten_variable_degree_induction π x hx.1 hJx _ * _ + ten_variable_degree_induction π x hx.1 hJx _ * _
          rw [h_loc_10644, h_loc_10644]
        have hunit : IsUnit ((ten_variable_degree_induction π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red
            ((𝓗.derivation_minor_term rfl π.toBase).t a * 𝒮.jacobian f * (𝓗.derivation_minor_term rfl π.toBase).D E₀))) := by
          simpa only [RingHom.coe_coe, map_mul, ConePolynomialSystem.derivation_minor_term, Fin.cast_refl, Function.comp_id,
            π.localized_derivation_coordinates, h_loc_10644, aeval_X, mul_assoc] using hu
        have HF := hF S _ (tangent_1 π v wed_100) hcov hmul a f E₀ hunit adjoint_conjugate_bracket_coordinates (fun e' => by
          simpa only [RingHom.coe_coe, ConePolynomialSystem.derivation_minor_term, h_loc_10644, tangent_to_base_eq, directional_map_variable,
            ConePolynomialSystem.conjugate_dual_list_criterion] using h_loc_20426 e') l
        simp only [π.frame_eq, tangent_to_base_eq, directional_map_variable, mul_assoc, ← Finset.mul_sum,
          RingHom.coe_coe] at HF
        simp only [mul_assoc, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) HF
        rw [weighted_matrix_sum_linear π hx.1 hJx hP l f e (fun c => v (.inl c) ^ p)]
      · simp [labeled_linear_part_eq_zero π hφ]
  · have hJx := aeval_relation_eq_zero_1 (scaled_root_bound.trans (Algebra.algebraMap_self_apply ω).symm)
    have h_loc_10644 := eval_reduction_to_base π hx.1 hJx
    by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_exists_128⟩ := hn α
      have hreg := (π.regular (ten_variable_degree_induction π x hx.1 hJx) α (by
        rw [h_loc_10644, h_exists_128, map_nsmul, nsmul_eq_mul]; exact mul_ne_zero hn hα.ne_zero)).1
      have finite_permutation_bound := hR k _ f E₀ (ξ ∘ π.exists_marked_curve_family f) hreg (by
        simpa only [RingHom.coe_coe, map_mul, π.localized_derivation_coordinates, h_loc_10644, ConePolynomialSystem.derivation_minor_term, Fin.cast_refl,
          Function.comp_id] using eva_108)
      simp only [eval_labeled_coefficients π hx.1 hJx hP₀ hP]
      simp only [RingHom.coe_coe, Function.comp_apply] at finite_permutation_bound
      exact finite_permutation_bound
    · exact (eva_108 (by rw [map_mul, aeval_zero_of_not_mem_range π hx.1 hJx hφ, zero_mul])).elim

end cone_indexed_coordinates

end w_arith.AbelianHeights_1.GradedOperatorExpansion
