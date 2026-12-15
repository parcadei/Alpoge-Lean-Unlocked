module
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Finset

namespace intermediate_field_polynomial_relation_7

section Coeffs
variable {E M : Type} [CommRing E]

def coefficients_in_subring_1 (A : Subring E) (g : MvPolynomial M E) : Prop := ∀ β, g.coeff β ∈ A

variable {A : Subring E}

theorem coefficients_in_subring_add {g h : MvPolynomial M E} (hg : coefficients_in_subring_1 A g) (hh : coefficients_in_subring_1 A h) :
    coefficients_in_subring_1 A (g + h) :=
  fun β => by simpa using A.add_mem (hg β) (hh β)

theorem mul_mem_polynomial_family {g h : MvPolynomial M E} (hg : coefficients_in_subring_1 A g) (hh : coefficients_in_subring_1 A h) :
    coefficients_in_subring_1 A (g * h) := by
  classical
  intro β
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hg _) (hh _)

theorem coefficients_in_subring_const {a : E} (ha : a ∈ A) : coefficients_in_subring_1 A (MvPolynomial.C a : MvPolynomial M E) := by
  classical
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

theorem coefficients_in_subring_one : coefficients_in_subring_1 A (1 : MvPolynomial M E) := by
  rw [← MvPolynomial.C_1]
  exact coefficients_in_subring_const A.one_mem

theorem coefficients_in_subring_var_mul {g : MvPolynomial M E} (i : M) (hg : coefficients_in_subring_1 A g) :
    coefficients_in_subring_1 A (MvPolynomial.X i * g) := by
  classical
  intro β
  rw [MvPolynomial.coeff_X_mul']
  split_ifs
  · exact hg _
  · exact A.zero_mem

theorem coefficients_in_subring_sum_1 {N : Type} {s : Finset N} {g : N → MvPolynomial M E}
    (h : ∀ x ∈ s, coefficients_in_subring_1 A (g x)) : coefficients_in_subring_1 A (∑ x ∈ s, g x) := by
  intro β
  rw [MvPolynomial.coeff_sum]
  exact A.sum_mem fun x hx => h x hx β

theorem coefficients_in_subring_rat_smul [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) (q : ℚ) {g : MvPolynomial M E}
    (hg : coefficients_in_subring_1 A g) : coefficients_in_subring_1 A (q • g) := by
  intro β
  rw [MvPolynomial.coeff_smul]
  exact hq q _ (hg β)

theorem coefficients_in_subring_differential [Fintype M] {D : M → E → E} (hD : ∀ i, ∀ a ∈ A, D i a ∈ A)
    {g : MvPolynomial M E} (hg : coefficients_in_subring_1 A g) : coefficients_in_subring_1 A (polynomial_differential_1 D g) := by
  classical
  unfold polynomial_differential_1
  refine coefficients_in_subring_sum_1 fun i _ => coefficients_in_subring_var_mul i (coefficients_in_subring_sum_1 fun β _ => ?_)
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hD i _ (hg β)
  · exact A.zero_mem

theorem coefficients_in_subring_iterate {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, coefficients_in_subring_1 A g → coefficients_in_subring_1 A (δ g)) (m : ℕ) {g : MvPolynomial M E} (hg : coefficients_in_subring_1 A g) :
    coefficients_in_subring_1 A (δ^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hδ _ ih

theorem series_coefficients_in_subring [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, coefficients_in_subring_1 A g → coefficients_in_subring_1 A (δ g)) {f : MvPolynomial M E} (hf : coefficients_in_subring_1 A f) (m : ℕ) :
    coefficients_in_subring_1 A (PowerSeries.coeff m (semilinear_degree_transfer δ f)) := by
  unfold semilinear_degree_transfer
  rw [PowerSeries.coeff_mk]
  exact coefficients_in_subring_rat_smul hq _
    (coefficients_in_subring_iterate (fun g hg => coefficients_in_subring_add (hδ g hg) (mul_mem_polynomial_family hf hg)) m coefficients_in_subring_one)

theorem polynomial_differential_eq_zero [Fintype M] {D : M → E → E} {g : MvPolynomial M E}
    (h : ∀ i β, D i (g.coeff β) = 0) : polynomial_differential_1 D g = 0 := by
  unfold polynomial_differential_1
  simp [h]

theorem polynomial_differential_const [Fintype M] {D : M → E → E} (hD : ∀ i, D i 0 = 0) (a : E) :
    polynomial_differential_1 D (MvPolynomial.C a) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i a) := by
  classical
  unfold polynomial_differential_1
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hD]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
    simp only [ha, ↓reduceIte, sum_singleton, MvPolynomial.coeff_monomial]
    rfl

end Coeffs

section FixedPairDecomposition
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type}
  [DecidableEq ι] {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P)

theorem partial_derivative_coordinate (j j' : 𝓑.sta_100) :
    Y.pd (.inl j') (Y.exists_bounded_homogeneous_reduction (.inl j)) = -(if j' = j then 1 else 0) := by
  rw [GermEmbedding.exists_bounded_homogeneous_reduction, map_sub, Y.partial_y_eq_zero, Y.pd_algebra_map, P.partial_coordinate]
  split_ifs with h h' h'
  · rw [𝓑.derivation_eq, map_one, map_one, zero_sub]
  · exact absurd (Sum.inl_injective h) h'
  · subst h'
    exact absurd rfl h
  · simp

theorem pd_inv_parameter_eq_zero (j : 𝓑.sta_100) (l : ι) : Y.pd (.inl j) (Y.exists_bounded_homogeneous_reduction (.inr l))⁻¹ = 0 := by
  rw [Derivation.leibniz_inv, GermEmbedding.exists_bounded_homogeneous_reduction, map_sub, Y.partial_y_eq_zero, Y.pd_algebra_map, P.partial_coordinate]
  simp

theorem rat_smul_mem_subalgebra (S : Subalgebra P.L Y.E) (q : ℚ) {a : Y.E} (ha : a ∈ S) : q • a ∈ S := by
  rw [Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact S.mul_mem (S.algebraMap_mem _) ha

variable {M : Type} [Fintype M]

theorem kernel_mem_away (𝒪 : MarkedSubalgebraFamily Y) (p : M ↪ ι)
    (hreg : ∀ l n i, Y.indexed_field_coefficient l n i ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hoff : ∀ l n v, v ∉ Set.range 𝒪.pt → Y.coordinate_pow_mem_of_homogeneous_system l n ∈ 𝒪.O v) (v : 𝒪.Λ)
    (hj : ∀ j, v ≠ 𝒪.pt (.inl j)) (hi : ∀ i, v ≠ 𝒪.pt (.inr (p i))) :
    coefficients_in_subring_1 (𝒪.O v).toSubring (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p i) 0)) := by
  refine coefficients_in_subring_sum_1 fun i _ => coefficients_in_subring_var_mul i (coefficients_in_subring_const ?_)
  by_cases wed_100 : v ∈ Set.range 𝒪.pt
  · obtain ⟨q, rfl⟩ := wed_100
    cases q with
    | inl j => exact absurd rfl (hj j)
    | inr l =>
      have eva_108 : p i ≠ l := fun h => hi i (h ▸ rfl)
      simpa [GermEmbedding.indexed_field_coefficient, eva_108] using hreg (p i) 0 l
  · exact hoff _ _ _ wed_100

variable [CharZero k]

def polynomial_derivation_1 (s : 𝓑.sta_100 → P.L) : Derivation ℚ Y.E Y.E :=
  (∑ j, algebraMap P.L Y.E (s j) • Y.pd (.inl j)).restrictScalars ℚ

theorem polynomial_derivation_eq_sum (s : 𝓑.sta_100 → P.L) (g : Y.E) :
    polynomial_derivation_1 Y s g = ∑ j, s j • Y.pd (.inl j) g := by
  simp [polynomial_derivation_1, Algebra.smul_def]

theorem polynomial_derivation_mem (𝒪 : MarkedSubalgebraFamily Y) (s : 𝓑.sta_100 → P.L) (l : 𝒪.Λ) {a : Y.E} (ha : a ∈ 𝒪.O l) :
    polynomial_derivation_1 Y s a ∈ 𝒪.O l := by
  rw [polynomial_derivation_eq_sum]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (𝒪.der_100 _ l a ha) _

theorem differential_linear_form (p : M → ι) {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = polynomial_differential_1 (fun i => ⇑(polynomial_derivation_1 Y (derivation_embedding_entry P (p i)))) g) :
    Y.indexed_polynomial_series p = semilinear_degree_transfer δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p i) 0)) := by
  unfold GermEmbedding.indexed_polynomial_series
  congr 1
  funext g
  rw [hδ]
  congr 1
  funext i a
  rw [polynomial_derivation_eq_sum]

theorem derivation_local_coefficients (𝒪 : MarkedSubalgebraFamily Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = polynomial_differential_1 (fun i => ⇑(polynomial_derivation_1 Y (derivation_embedding_entry P (p i)))) g) (l : 𝒪.Λ)
    {f : MvPolynomial M Y.E} (hf : coefficients_in_subring_1 (𝒪.O l).toSubring f) (m : ℕ) :
    coefficients_in_subring_1 (𝒪.O l).toSubring (PowerSeries.coeff m (semilinear_degree_transfer δ f)) :=
  series_coefficients_in_subring (fun q _ ha => rat_smul_mem_subalgebra Y _ q ha)
    (fun g hg => (hδ g).symm ▸ coefficients_in_subring_differential (fun _ _ ha => polynomial_derivation_mem Y 𝒪 _ l ha) hg) hf m

theorem local_series_coeff_mem (𝒪 : MarkedSubalgebraFamily Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = polynomial_differential_1 (fun i => ⇑(polynomial_derivation_1 Y (derivation_embedding_entry P (p i)))) g) (l : 𝒪.Λ) (m : ℕ)
    {g : MvPolynomial M Y.E} (hg : coefficients_in_subring_1 (𝒪.O l).toSubring g) :
    coefficients_in_subring_1 (𝒪.O l).toSubring ((⇑δ)^[m] g) :=
  coefficients_in_subring_iterate
    (fun g hg => (hδ g).symm ▸ coefficients_in_subring_differential (fun _ _ ha => polynomial_derivation_mem Y 𝒪 _ l ha) hg) m hg

theorem coordinate_derivation_relation (hT : ResidueActionInvariance) (𝒪 : MarkedSubalgebraFamily Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = polynomial_differential_1 (fun i => ⇑(polynomial_derivation_1 Y (derivation_embedding_entry P (p i)))) g)
    (hq : ∀ l j, Y.coordinate_pow_mem_of_homogeneous_system l 0 + derivation_embedding_entry P l j • (Y.exists_bounded_homogeneous_reduction (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)))
    (j : 𝓑.sta_100) (m : ℕ) (β : M →₀ ℕ) :
    Y.exists_bounded_homogeneous_reduction (.inl j) * (PowerSeries.coeff m
      (semilinear_degree_transfer δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p i) 0)))).coeff β ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  set z := Y.exists_bounded_homogeneous_reduction (.inl j)
  set f : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p i) 0)
  set g : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (-(derivation_embedding_entry P (p i) j • z⁻¹))
  have hz : z ≠ 0 := 𝒪.homogeneous_reduction_ne_zero_1 _
  have h_loc_873 : δ (MvPolynomial.C z) = g * MvPolynomial.C z := by
    rw [hδ, polynomial_differential_const (fun i => map_zero _), Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← map_mul, polynomial_derivation_eq_sum]
    congr 2
    simp only [z, partial_derivative_coordinate, smul_neg, smul_ite, smul_zero, sum_neg_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, neg_mul, smul_mul_assoc, inv_mul_cancel₀ hz]
  have hfg : f - g = ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p i) 0 + derivation_embedding_entry P (p i) j • z⁻¹) := by
    simp only [f, g, ← sum_sub_distrib, map_add, map_neg]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hA : coefficients_in_subring_1 (𝒪.O (𝒪.pt (.inl j))).toSubring (f - g) := by
    rw [hfg]
    exact coefficients_in_subring_sum_1 fun i _ => coefficients_in_subring_var_mul i (coefficients_in_subring_const (hq (p i) j))
  rw [← MvPolynomial.coeff_C_mul, show f = g + (f - g) by ring, (hT (MvPolynomial M Y.E) δ).1, PowerSeries.coeff_mul, mul_sum]
  refine coefficients_in_subring_sum_1 (A := (𝒪.O (𝒪.pt (.inl j))).toSubring) (fun x _ => ?_) β
  rw [← mul_assoc, (hT (MvPolynomial M Y.E) δ).2.2.1 g (MvPolynomial.C z) x.1 h_loc_873]
  exact mul_mem_polynomial_family (coefficients_in_subring_rat_smul (fun q _ ha => rat_smul_mem_subalgebra Y _ q ha) _
    (local_series_coeff_mem Y 𝒪 p hδ _ _ (coefficients_in_subring_const (𝒪.coord_mem_local_ring _))))
    (derivation_local_coefficients Y 𝒪 p hδ _ hA _)

theorem exists_chart_denominator_outside_prime (hT : ResidueActionInvariance) (𝒪 : MarkedSubalgebraFamily Y) (p : M ↪ ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = polynomial_differential_1 (fun i => ⇑(polynomial_derivation_1 Y (derivation_embedding_entry P (p i)))) g)
    (hreg : ∀ l n i, Y.indexed_field_coefficient l n i ∈ 𝒪.O (𝒪.pt (.inr i))) (i : M) :
    ∃ χ : PowerSeries (MvPolynomial M Y.E),
      (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      semilinear_degree_transfer δ (∑ l, MvPolynomial.X l * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p l) 0)) =
        parameter_series (MvPolynomial.X i * MvPolynomial.C (Y.exists_bounded_homogeneous_reduction (.inr (p i)))⁻¹) * χ := by
  classical
  set w := (Y.exists_bounded_homogeneous_reduction (.inr (p i)))⁻¹
  set f : MvPolynomial M Y.E := ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.coordinate_pow_mem_of_homogeneous_system (p l) 0)
  have hr : f - MvPolynomial.X i * MvPolynomial.C w =
      ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.indexed_field_coefficient (p l) 0 (p i)) := by
    simp only [f, GermEmbedding.indexed_field_coefficient, map_sub, mul_sub, sum_sub_distrib, p.injective.eq_iff, zero_add,
      pow_one, apply_ite MvPolynomial.C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, w]
  have h0 : δ (MvPolynomial.X i * MvPolynomial.C w) = 0 := by
    rw [hδ]
    refine polynomial_differential_eq_zero fun l β => ?_
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [polynomial_derivation_eq_sum]
      simp [w, pd_inv_parameter_eq_zero]
    · exact map_zero _
  refine ⟨semilinear_degree_transfer δ (f - MvPolynomial.X i * MvPolynomial.C w), fun m β => ?_, ?_⟩
  · refine derivation_local_coefficients Y 𝒪 p hδ _ ?_ m β
    rw [hr]
    exact coefficients_in_subring_sum_1 fun l _ => coefficients_in_subring_var_mul l (coefficients_in_subring_const (hreg _ _ _))
  · rw [← (hT (MvPolynomial M Y.E) δ).2.1 _ h0, ← (hT (MvPolynomial M Y.E) δ).1, add_sub_cancel]

end FixedPairDecomposition

end intermediate_field_polynomial_relation_7

open intermediate_field_polynomial_relation_7 in
theorem intermediate_field_polynomial_relation_holds : intermediate_field_polynomial_relation_7 := by
  intro hT hP h_loc_18133 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  obtain ⟨hreg, hoff, hq, -⟩ := h_loc_18133 k K 𝓑 ι P Y 𝒪
  obtain ⟨δ, hδ⟩ := (hP Y.E M fun i => polynomial_derivation_1 Y (derivation_embedding_entry P (p i))).1
  rw [differential_linear_form Y p hδ]
  exact ⟨fun m β v hj hi => derivation_local_coefficients Y 𝒪 p hδ v (kernel_mem_away Y 𝒪 p hreg hoff v hj hi) m β,
    fun m β j => coordinate_derivation_relation Y hT 𝒪 p hδ hq j m β, exists_chart_denominator_outside_prime Y hT 𝒪 p hδ hreg⟩

end Corollaries_1.Curves_1
