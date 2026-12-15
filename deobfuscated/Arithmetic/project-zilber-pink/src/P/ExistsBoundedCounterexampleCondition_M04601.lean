import P.WittCoordinateLift_M45598
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
variable {n l p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : transform_compatible n A} {x y Z Z' : complex_coordinate_condition n A} {S T U : Set (Fin l → ℤ)}

variable (H) in
def GermExpressionBound (S : Set (Fin l → ℤ)) (g : transform_compatible n A) : Prop := ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ S
variable (H) in
def valuation_tuple_equivalent (S : Set (Fin l → ℤ)) (x : complex_coordinate_condition n A) : Prop := ∀ i, x i ≠ 0 → H.wt i ∈ S
theorem GermExpressionBound.mul (a : GermExpressionBound H S g) (b : GermExpressionBound H T g') (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : GermExpressionBound H U (g * g') := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * g' c j ≠ 0 from e)
  exact sub_add_sub_cancel (H.wt i) (H.wt c) (H.wt j) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ _ (right_ne_zero_of_mul e))
theorem GermExpressionBound.aeval_preserves_congruence (a : GermExpressionBound H S g) (b : valuation_tuple_equivalent H T x) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : valuation_tuple_equivalent H U (g *ᵥ x) := fun i e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * x c ≠ 0 from e)
  exact sub_add_cancel (H.wt i) (H.wt c) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ (right_ne_zero_of_mul e))
theorem GermExpressionBound.add (a : GermExpressionBound H S g) (b : GermExpressionBound H S g') : GermExpressionBound H S (g + g') := fun i j e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i j z)) (by_contra fun z => c (b i j z))).trans (add_zero 0))
theorem GermExpressionBound.smul (a : GermExpressionBound H S g) (c : A) : GermExpressionBound H S (c • g) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem GermExpressionBound.map (a : GermExpressionBound H S g) (τ : A →+* B) : GermExpressionBound H S (g.map τ) := fun i j e => a i j fun z => e ((congrArg τ z).trans (map_zero τ))
theorem valuation_tuple_equivalent.add (a : valuation_tuple_equivalent H S x) (b : valuation_tuple_equivalent H S y) : valuation_tuple_equivalent H S (x + y) := fun i e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i z)) (by_contra fun z => c (b i z))).trans (add_zero 0))
theorem valuation_tuple_equivalent.smul (a : valuation_tuple_equivalent H S x) (c : A) : valuation_tuple_equivalent H S (c • x) := fun i e => a i (right_ne_zero_of_mul e)
theorem valuation_tuple_equivalent.exi_106 (a : valuation_tuple_equivalent H S x) : valuation_tuple_equivalent H S (-x) := fun i e => a i (neg_ne_zero.1 e)
theorem valuation_tuple_equivalent.map (a : valuation_tuple_equivalent H S x) (τ : A →+* B) : valuation_tuple_equivalent H S (τ ∘ x) := fun i e => a i fun z => e ((congrArg τ z).trans (map_zero τ))
theorem diagonal_germ_bound (h : 0 ∈ S) (d : Fin n → A) : GermExpressionBound H S (diagonal d) := fun i j e => by
  obtain rfl : i = j := by_contra fun c => e (diagonal_apply_ne d c)
  rwa [sub_self]
theorem ad_entry (x : complex_coordinate_condition n A) (i j : Fin n) : ad H.L A x i j = ∑ c, x c * H.L.c c i j := by simp [ad, Matrix.sum_apply]
theorem valuation_tuple_equivalent.ad (a : valuation_tuple_equivalent H S x) : GermExpressionBound H S (ad H.L A x) := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ad_entry x i j ▸ e)
  rw [H.transfer_invariant_valuation_predicate c j i fun z => e (by rw [z, Int.cast_zero, mul_zero]), add_sub_cancel_right]
  exact a c (left_ne_zero_of_mul e)
theorem GermExpressionBound.presentation_support_restriction (M : AddSubmonoid (Fin l → ℤ)) (a : GermExpressionBound H M g) (r : IsRegular g.det) (b : GermExpressionBound H S (k * g))
    (h : ∀ s ∈ S, ∀ t ∈ M, s + t ∈ S) : GermExpressionBound H S k := by
  have m : ∀ q : Polynomial A, GermExpressionBound H M (Polynomial.aeval g q) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact diagonal_germ_bound M.zero_mem _
    | add _ _ u v => rw [map_add]; exact u.add v
    | monomial j c u => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact u.mul a fun _ s _ t => M.add_mem s t
  have e := congrArg (Polynomial.aeval g) (Polynomial.X_mul_divX_add g.charpoly)
  rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have s := b.mul (m g.charpoly.divX) h
  rw [mul_assoc, eq_neg_of_add_eq_zero_left e, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at s
  refine fun i j z => s i j (neg_ne_zero.2 fun c => z (r.left.mul_left_eq_zero_iff.1 ?_))
  rw [det_eq_sign_charpoly_coeff, mul_assoc]
  exact (congrArg _ c).trans (mul_zero _)
theorem GermExpressionBound.exi_104 (M : AddSubmonoid (Fin l → ℤ)) (a : GermExpressionBound H M g) (u : IsUnit g.det) : GermExpressionBound H M g⁻¹ :=
  a.presentation_support_restriction M u.isRegular (by rw [nonsing_inv_mul _ u]; exact diagonal_germ_bound M.zero_mem _) fun _ s _ t => M.add_mem s t
variable (μ) in
def localized_indicator_weight_sub_eq : AddSubmonoid (Fin l → ℤ) where
  carrier := {s | 0 ≤ s ⬝ᵥ μ}
  zero_mem' := (zero_dotProduct μ).ge
  add_mem' {a b} s t := (add_nonneg (show 0 ≤ a ⬝ᵥ μ from s) (show 0 ≤ b ⬝ᵥ μ from t)).trans_eq (add_dotProduct _ _ _).symm
theorem complex_eigenspace_factorization : RingBifiltration H μ g ↔ GermExpressionBound H (localized_indicator_weight_sub_eq μ) g := forall₂_congr fun i j => by
  show _ ↔ (_ → 0 ≤ _ ⬝ᵥ μ)
  rw [sub_dotProduct, sub_nonneg, ← not_lt, not_imp_not]
theorem exists_leibniz_correction (a : RingBifiltration H μ g) (b : RingBifiltration H μ g') : RingBifiltration H μ (g * g') :=
  complex_eigenspace_factorization.2 ((complex_eigenspace_factorization.1 a).mul (complex_eigenspace_factorization.1 b) fun _ s _ t => (localized_indicator_weight_sub_eq μ).add_mem s t)
theorem exists_nonzero_product_inv_mem (a : RingBifiltration H μ g) (u : IsUnit g.det) : RingBifiltration H μ g⁻¹ := complex_eigenspace_factorization.2 ((complex_eigenspace_factorization.1 a).exi_104 _ u)
theorem ring_bifiltration_of_mul_right (a : RingBifiltration H μ g) (r : IsRegular g.det) (b : RingBifiltration H μ (k * g)) : RingBifiltration H μ k :=
  complex_eigenspace_factorization.2 ((complex_eigenspace_factorization.1 a).presentation_support_restriction _ r (complex_eigenspace_factorization.1 b) fun _ s _ t => (localized_indicator_weight_sub_eq μ).add_mem s t)
theorem induced_homology_map (a : RingBifiltration H μ g) (τ : A →+* B) : RingBifiltration H μ (g.map τ) := fun i j h => (congrArg τ (a i j h)).trans (map_zero τ)
theorem map_matrix_ad (τ : A →+* B) (v : complex_coordinate_condition n A) : ad H.L B (τ ∘ v) = (ad H.L A v).map τ := by
  ext i j; simp [ad_entry]
theorem map_mul_vec_comp_eq_comp_mul_vec (τ : A →+* B) (G : transform_compatible n A) (v : complex_coordinate_condition n A) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem matrix_relation_change_basis (τ : A →+* B) {c : A} (h : ∀ x, c • (g * ad H.L A x) = ad H.L A (g *ᵥ x) * g) (v : complex_coordinate_condition n B) :
    τ c • (g.map τ * ad H.L B v) = ad H.L B (g.map τ *ᵥ v) * g.map τ := by
  have q : ∀ i, τ c • (g.map τ * ad H.L B (Pi.single i 1)) = ad H.L B (g.map τ *ᵥ Pi.single i 1) * g.map τ := fun i => by
    rw [show (Pi.single i 1 : complex_coordinate_condition n B) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      map_mul_vec_comp_eq_comp_mul_vec, map_matrix_ad, map_matrix_ad, ← Matrix.map_mul, ← Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => (map_mul τ _ _).symm
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, L.ad_sum_1, L.ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_comm (τ c), q]
theorem analytic_at_det_of_entries (a : valuation_transform_condition H Λ g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 a.1.1
theorem one_action_witt_lift : valuation_transform_condition H Λ (1 : transform_compatible n A) := ⟨⟨isUnit_one, fun x => by simp⟩, diagonal_germ_bound (H := H) (S := Λ) Λ.zero_mem _⟩
theorem siegel_arithmetic_action_mul (a : valuation_transform_condition H Λ g) (b : valuation_transform_condition H Λ g') : valuation_transform_condition H Λ (g * g') :=
  ⟨⟨a.1.1.mul b.1.1, L.SurjectiveParabolicLieEndomorphism.mul a.1.2 b.1.2⟩, GermExpressionBound.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 b.2 fun _ s _ t => Λ.add_mem s t⟩
theorem eval_fixed_of_mem (a : valuation_transform_condition H Λ g) : valuation_transform_condition H Λ g⁻¹ := ⟨⟨isUnit_nonsing_inv_iff.2 a.1.1, L.SurjectiveParabolicLieEndomorphism.exi_104 a.1.2 (mul_nonsing_inv _ (analytic_at_det_of_entries a))⟩,
  GermExpressionBound.exi_104 Λ.toAddSubmonoid a.2 (analytic_at_det_of_entries a)⟩
theorem map_aeval_matrix (a : valuation_transform_condition H Λ g) (τ : A →+* B) : valuation_transform_condition H Λ (g.map τ) := ⟨⟨a.1.1.map τ.mapMatrix, fun v => by
  simpa using matrix_relation_change_basis τ (c := 1) (fun x => (one_smul _ _).trans (a.1.2 x)) v⟩, GermExpressionBound.map (H := H) (S := Λ) a.2 τ⟩
theorem map_weighted_eval_sum_iff (u : IsUnit g.det) (τ : A →+* B) : g⁻¹.map τ = (g.map τ)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero τ) (map_one τ)])).symm
theorem map_canonical_polynomial (τ : A →+* B) : (bounded_bilinear_relation_complexity p H μ A).map τ = bounded_bilinear_relation_complexity p H μ B := by
  rw [bounded_bilinear_relation_complexity, diagonal_map (map_zero τ)]; simp only [map_pow, map_natCast]; rfl
theorem bilinear_left_cancel (r : IsRegular (p : A)) (e : bounded_bilinear_relation_complexity p H μ A * g = bounded_bilinear_relation_complexity p H μ A * g') : g = g' := Matrix.ext fun i j =>
  (r.pow _).left ((diagonal_mul _ g i j).symm.trans ((congrFun₂ e i j).trans (diagonal_mul _ g' i j)))
theorem smul_cancel_of_regular {c : A} (r : IsRegular c) (e : c • g = c • g') : g = g' := Matrix.ext fun i j => r.left (congrFun₂ e i j)

variable (H μ A) in
structure PairedRepresentationBounds : Prop where
  k : IsUnit (scaled_mul_mem_filtration H.L A).det
  log_height_ratio_le : IsUnit (6 : A)
  w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1
theorem map_scaled_matrix (τ : A →+* B) : (scaled_mul_mem_filtration H.L A).map τ = scaled_mul_mem_filtration H.L B := Matrix.ext fun _ _ => map_intCast τ _
theorem lie_word_functional_of_index_bounds (s : growth_subalgebra.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds H μ A := by
  refine ⟨(scaled_mul_mem_filtration H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (scaled_mul_mem_filtration H.L A).det = (scaled_mul_mem_filtration H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (map_scaled_matrix _))).symm
  exact ⟨d A ▸ u _ (fun z => s.scaled_mul_mem_filtration (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
variable (H μ) in
def canonical_transform (A : Type) [CommRing A] : transform_compatible n A := diagonal fun i => ((H.wt i ⬝ᵥ μ : ℤ) : A)
variable (H μ) in
def lie_coordinate_transform (A : Type) [CommRing A] : transform_compatible n A := diagonal fun i => if H.wt i ⬝ᵥ μ = -1 then 1 else 0
variable (H μ) in
def exists_computable_bound (g : transform_compatible n A) : transform_compatible n A := lie_coordinate_transform H μ A * g * lie_coordinate_transform H μ A + (1 - lie_coordinate_transform H μ A)
theorem int_102 : lie_coordinate_transform H μ A * lie_coordinate_transform H μ A = lie_coordinate_transform H μ A := by
  rw [lie_coordinate_transform, diagonal_mul_diagonal]; congr; ext i; split_ifs <;> simp
theorem parabolic_conjugation_integrality (a b c : Fin n → A) (h : ∀ q i j, H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ → a i = b q * c j) (x : complex_coordinate_condition n A) :
    diagonal a * ad H.L A x = ad H.L A (diagonal b *ᵥ x) * diagonal c := Matrix.ext fun i j => by
  rw [diagonal_mul, mul_diagonal, ad_entry, ad_entry, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  · rw [mulVec_diagonal, h q i j (by rw [H.transfer_invariant_valuation_predicate q j i z, add_dotProduct])]; ring
theorem lie_transform_transpose_intertwines : (lie_coordinate_transform H (-μ) A)ᵀ * scaled_mul_mem_filtration H.L A = scaled_mul_mem_filtration H.L A * lie_coordinate_transform H μ A := Matrix.ext fun i j => by
  rw [lie_coordinate_transform, lie_coordinate_transform, diagonal_transpose, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : (H.L.c i * H.L.c j).trace = 0
  · simp [scaled_mul_mem_filtration, z]
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, ∑ b, H.L.c i a b * H.L.c j b a ≠ 0 from z)
  obtain ⟨b, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have e := congrArg (· ⬝ᵥ μ) ((H.transfer_invariant_valuation_predicate i b a (left_ne_zero_of_mul z)).trans (congrArg _ (H.transfer_invariant_valuation_predicate j a b (right_ne_zero_of_mul z))))
  simp only [add_dotProduct] at e
  rw [dotProduct_neg, show -(H.wt i ⬝ᵥ μ) = H.wt j ⬝ᵥ μ by omega]

namespace PairedRepresentationBounds
variable (G : PairedRepresentationBounds H μ A)
include G
theorem map (τ : A →+* B) : PairedRepresentationBounds H μ B := ⟨(τ.map_det (scaled_mul_mem_filtration H.L A)).trans (congrArg det (map_scaled_matrix τ)) ▸ G.k.map τ, map_ofNat τ 6 ▸ G.log_height_ratio_le.map τ, G.w⟩
theorem exi_106 : PairedRepresentationBounds H (-μ) A := ⟨G.k, G.log_height_ratio_le, fun i => by rw [dotProduct_neg, abs_neg]; exact G.w i⟩
theorem exists_rescaled_parameter_bounds : Ring.inverse (2 : A) * 2 = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.log_height_ratio_le))
theorem coordinate_eq_zero_of_single_mem_span (h : ∀ y, y ⬝ᵥ scaled_mul_mem_filtration H.L A *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← nonsing_inv_mul _ G.k, ← mulVec_mulVec, show scaled_mul_mem_filtration H.L A *ᵥ x = 0 from
    funext fun i => (single_one_dotProduct i _).symm.trans (h _), mulVec_zero]
theorem inj (e : ad H.L A x = ad H.L A y) : x = y := sub_eq_zero.1 (G.coordinate_eq_zero_of_single_mem_span fun z => by
  rw [L.dot_killing_mul_vec_eq_trace_2, L.ad_sub_1, e, sub_self, mul_zero, trace_zero])
theorem sum_mul_map_sub_sum (a : GermExpressionBound H S (ad H.L A x)) : valuation_tuple_equivalent H S x := by
  classical
  have : (fun c => if H.wt c ∈ S then x c else 0) = x := G.inj (Matrix.ext fun i j => by
    by_cases m : H.wt i - H.wt j ∈ S
    · rw [ad_entry, ad_entry]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : H.L.c c i j = 0
      · simp [z]
      · rw [H.transfer_invariant_valuation_predicate c j i z, add_sub_cancel_right] at m
        simp [m]
    · exact (by_contra fun z => m (valuation_tuple_equivalent.ad (fun c e => by_contra fun q => e (by simp [q])) i j z)).trans
        (by_contra fun z => m (a i j (Ne.symm z))))
  exact fun i e => by_contra fun q => e (by rw [← this]; simp [q])
theorem exists_separating_vanishing_polynomial : ∃ h, ad H.L A h = canonical_transform H μ A := by
  obtain ⟨h, e⟩ : ∃ h, scaled_mul_mem_filtration H.L A *ᵥ h = fun i => (ad H.L A (Pi.single i 1) * canonical_transform H μ A).trace :=
    ⟨(scaled_mul_mem_filtration H.L A)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ G.k, one_mulVec]⟩
  have t : ∀ x, (ad H.L A x * (ad H.L A h - canonical_transform H μ A)).trace = 0 := fun x => by
    rw [mul_sub, trace_sub, ← L.dot_killing_mul_vec_eq_trace_2, e, sub_eq_zero]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [L.ad_sum_1, L.ad_smul_of_comm_ring, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  have d : ∀ x, ad H.L A (canonical_transform H μ A *ᵥ x) = canonical_transform H μ A * ad H.L A x - ad H.L A x * canonical_transform H μ A := fun x => Matrix.ext fun i j => by
    rw [canonical_transform, Matrix.sub_apply, diagonal_mul, mul_diagonal, ad_entry, ad_entry, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : H.L.c q i j = 0
    · simp [z]
    · rw [mulVec_diagonal, H.transfer_invariant_valuation_predicate q j i z, add_dotProduct]; push_cast; ring
  refine ⟨h, sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun j => (G.coordinate_eq_zero_of_single_mem_span fun y => ?_).trans (zero_mulVec _).symm)⟩
  rw [← t (ad H.L A (Pi.single j 1) *ᵥ y), L.dot_killing_mul_vec_eq_trace_2, sub_mulVec, L.ad_sub_1, d, L.ad_mul_vec_eq_commutator, L.ad_mul_vec_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm (ad H.L A (Pi.single j 1))]
def h : complex_coordinate_condition n A := G.exists_separating_vanishing_polynomial.choose
theorem adjoint_eq_canonical_transform : ad H.L A G.h = canonical_transform H μ A := G.exists_separating_vanishing_polynomial.choose_spec
theorem valuation_tuple_equiv_zero : valuation_tuple_equivalent H {0} G.h := G.sum_mul_map_sub_sum (G.adjoint_eq_canonical_transform ▸ diagonal_germ_bound (Set.mem_singleton 0) _)
theorem map_paired_representation (τ : A →+* B) (G' : PairedRepresentationBounds H μ B) : τ ∘ G.h = G'.h := G'.inj (by
  rw [map_matrix_ad, adjoint_eq_canonical_transform, adjoint_eq_canonical_transform, canonical_transform, diagonal_map (map_zero τ)]; simp only [map_intCast]; rfl)
theorem span_products_eq_prod_span (a : GermExpressionBound H {s | s ⬝ᵥ μ < -2} g) : g = 0 := Matrix.ext fun i j => by_contra fun z => by
  have := a i j z; have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct] at *; omega
omit G in
theorem lo (a : wit_100 H μ Λ Z) : GermExpressionBound H {s | s ⬝ᵥ μ = -1} (ad H.L A Z) := valuation_tuple_equivalent.ad fun i e => (a i e).1
theorem norm_bound_operator_action (a : wit_100 H μ Λ Z) (b : wit_100 H μ Λ Z') : ad H.L A Z *ᵥ Z' = 0 := funext fun i => by_contra fun z => by
  have := (lo a).aeval_preserves_congruence (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ = -2}) (fun i e => (b i e).1)
    (fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) i z
  have := abs_le.1 (G.w i)
  simp only [Set.mem_setOf] at *; omega
theorem exi_200 {Z'' : complex_coordinate_condition n A} (a : wit_100 H μ Λ Z) (b : wit_100 H μ Λ Z') (c : wit_100 H μ Λ Z'') :
    ad H.L A Z * (ad H.L A Z' * ad H.L A Z'') = 0 := G.span_products_eq_prod_span ((lo a).mul ((lo b).mul (U := {s | s ⬝ᵥ μ = -2}) (lo c)
  fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) fun _ s _ t =>
    ((add_dotProduct _ _ _).trans (congrArg₂ _ s t)).trans_lt (by norm_num))
theorem determinant_product_equations_add (a : wit_100 H μ Λ Z) (b : wit_100 H μ Λ Z') : ex H (Z + Z') = ex H Z * ex H Z' := by
  have c : ad H.L A Z' * ad H.L A Z = ad H.L A Z * ad H.L A Z' := by rw [← sub_eq_zero, ← L.ad_mul_vec_eq_commutator, G.norm_bound_operator_action b a, L.ad_zero_2]
  simp only [ex, L.ad_add_3, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, c, G.exi_200 a a b,
    G.exi_200 a b b, mul_zero, smul_zero, add_zero]
  linear_combination (norm := module) G.exists_rescaled_parameter_bounds • (ad H.L A Z * ad H.L A Z')
omit G in
theorem ex_zero_2 : ex H (0 : complex_coordinate_condition n A) = 1 := by simp [ex, L.ad_zero_2]
theorem ex_mul_ex_eq_one_of_add_eq_zero (a : wit_100 H μ Λ Z) : ex H (-Z) * ex H Z = 1 := by
  rw [← G.determinant_product_equations_add (valuation_tuple_equivalent.exi_106 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) a) a, neg_add_cancel, ex_zero_2]
theorem map_exp_sub_of_intertwines (τ : A →+* B) (Z : complex_coordinate_condition n A) : (ex H Z).map τ = ex H (τ ∘ Z) := by
  have : τ (Ring.inverse 2) = Ring.inverse 2 := by
    linear_combination Ring.inverse 2 * ((congrArg (τ _ * ·) (map_ofNat τ 2)).symm.trans ((map_mul τ _ _).symm.trans
      ((congrArg τ G.exists_rescaled_parameter_bounds).trans (map_one τ)))) - τ (Ring.inverse 2) * (G.map τ).exists_rescaled_parameter_bounds
  rw [ex, ex, map_matrix_ad, ← this, sq, sq, ← Matrix.map_mul]
  generalize ad H.L A Z * ad H.L A Z = M
  ext i j
  simp [one_apply, apply_ite τ]
theorem extension_condition_of_polynomial_subspace (a : wit_100 H μ Λ Z) : valuation_transform_condition H Λ (ex H Z) := by
  have s : GermExpressionBound H Λ (ad H.L A Z) := valuation_tuple_equivalent.ad fun i e => (a i e).2
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (G.ex_mul_ex_eq_one_of_add_eq_zero a)), fun x => ?_⟩, ((diagonal_germ_bound (H := H) (S := Λ) Λ.zero_mem _).add s).add
    (GermExpressionBound.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  have t := G.exi_200 a a a
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.ad_mul_vec_eq_commutator, zero_mulVec, L.ad_zero_2] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.ad_add_3, L.ad_smul_of_comm_ring, L.ad_mul_vec_eq_commutator]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := smul_cancel_of_regular G.log_height_ratio_le.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.exists_rescaled_parameter_bounds • (a * (b * a) - b * (a * a))
theorem extension_apply_lower (a : wit_100 H μ Λ Z) (b : wit_100 H μ Λ Z') : ex H Z *ᵥ Z' = Z' := by
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, G.norm_bound_operator_action a b, mulVec_zero, smul_zero, add_zero]
theorem exp_mul_vec_eq_add (a : wit_100 H μ Λ Z) : ex H Z *ᵥ G.h = G.h + Z := by
  have : ad H.L A Z *ᵥ G.h = Z := by
    rw [L.ad_mul_vec_eq_neg_swap, adjoint_eq_canonical_transform]
    ext i
    by_cases z : Z i = 0
    · simp [canonical_transform, mulVec_diagonal, z]
    · simp [canonical_transform, mulVec_diagonal, (a i z).1]
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, this, G.norm_bound_operator_action a a, smul_zero, add_zero]
end PairedRepresentationBounds

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
