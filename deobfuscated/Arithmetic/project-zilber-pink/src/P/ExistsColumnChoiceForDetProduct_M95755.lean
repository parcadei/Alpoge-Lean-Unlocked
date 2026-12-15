import P.VanishingOfBaseFieldVanishing_M69940
import P.LieWordBoundOfInjectiveSumElim_M12100
import P.ExistsQuarticDuplicationMatrix_M32951

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.K.R
open MvPolynomial Matrix Function AckermannBounds_1 P
variable {R n : ℕ} {β σ τ : Type} [WeightedAutomorphyFactor ℂ β] [Fintype σ] [Fintype τ]
instance {b : ContainsSpecialLinear_1 R} : ProductCoordinateModel complex_automorphic_norm (coordinate_row_pairing b) := NormalizedMultiplicativeWeight.complex_automorphic_norm_spec.coordinate_row_pairing b
theorem lie_representation_of_projector {a : σ → ℂ} {c : β} (h : ArithmeticProjectorData ℂ n a c) (x) : LieRepresentationData n a (WeightedAutomorphyFactor.e (K := ℂ) c x) := by
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  rw [zero_free_polydisc_of_coeff_dependent] at s
  obtain ⟨p, d, q, e⟩ := opt Q
  have e : ∀ t, p.eval₂ (aeval a : _ →ₐ[Alg_100] ℂ) t = ev (a, t) (map (algebraMap Alg_100 ℂ) Q) := fun t => (e ℂ a t).trans
    ((congrArg (eval₂ _ · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans (eval_map ..).symm)
  exact ⟨p, d.trans s.1, fun l => ⟨(q l).1.trans s.1, fun m => ((q l).2 m).elim fun m' r => r ▸ s.2 m'⟩, (e _).trans z, fun r => o (by
    rw [← e, Polynomial.eval₂_eq_eval_map]; exact (congrArg _ r).trans Polynomial.eval_zero)⟩
section
variable {B C : Type} [CommRing B] [Algebra Alg_100 B] [CommRing C] [Algebra Alg_100 C] {a : σ → B} {c : B}
omit [Fintype σ]
theorem lie_representation_data_mono (h : LieRepresentationData n a c) (l : n ≤ R) : LieRepresentationData R a c := h.imp fun _ q => ⟨q.1.trans l, fun i => closed_projective_embedding_mono (q.2.1 i) l, q.2.2⟩
theorem exists_arithmetic_action_factorization {ψ : B →ₐ[Alg_100] C} (i : Injective ψ) : LieRepresentationData n (ψ ∘ a) (ψ c) ↔ LieRepresentationData n a c := exists_congr fun p => by
  rw [(map_eval_of_algebra_hom ψ a p).1, (map_eval_of_algebra_hom ψ a p).2, map_eq_zero_iff ψ i, Polynomial.map_ne_zero_iff i]
end
variable (b : ContainsSpecialLinear_1 R) (s : Fintype.card σ ≤ R)
include b s
theorem exists_column_choice_for_det_product (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds) (t : Fintype.card τ ≤ R) {S : (σ → ℂ) → Prop} (h : bounded_automorphy_condition R S) {a} (m : S a)
    (l : ∀ w, S w → ∀ P : MvPolynomial σ Alg_100, aeval a P = 0 → aeval w P = 0) {c : τ → ℂ} (u : ∀ x, LieRepresentationData R a (c x)) (P : MvPolynomial (σ ⊕ τ) Alg_100)
    (z : aeval (Sum.elim a c) P = 0) : P ∈ Ideal.span {Q | ZeroFreePolydisc (A 21 R) Q ∧ aeval (Sum.elim a c) Q = 0} := by
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨s⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨t⟩
  choose p d q e o using u
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) h).comp
  have := fun x => (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing b) (bounded_polynomial_evaluation b s (d x) (q x))).comp₂ (g := fun (w : σ → ℂ) (t : ℂ) => (p x).eval₂ (aeval w : _ →ₐ[Alg_100] ℂ) t)
  have D : bounded_automorphy_condition (A 12 R) fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w.2 ∘ .inl) : _ →ₐ[Alg_100] ℂ) (w.2 (.inr x)) = 0 :=
    quotient_mem_of_not_exceptional (coordinate_row_pairing b) 12
  obtain ⟨J, g, le, k⟩ := transcendence_basis_derivation_estimate (Z := {w | S (w ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[Alg_100] ℂ) (w (.inr x)) = 0}) (c := c)
    ⟨m, e⟩ (fun w y => l _ y.1) (fun w y => y.2) o
  have := (((eval_eq_zero_of_mapped_theta_vanishing Unit (σ ⊕ τ) _ _ () (extend_rational_matrix_algebra b 12) (o097893 (coordinate_row_pairing b) _ 12) (o097893 (coordinate_row_pairing b) _ 12) D).2 J (.inr g)).2 nofun).le (k P z)
  refine mem_span_of_map_mem_span (L := ℂ) (Ideal.span_mono ?_ this)
  rintro f ⟨v, y⟩
  obtain ⟨Q, y', rfl⟩ := lift y
  exact ⟨Q, ⟨closed_projective_embedding_mono y' (weighted_polynomial_submodule_of_lattice_pairs 9 12 R).le, (aeval_map_algebraMap ℂ _ Q).symm.trans (le _ v)⟩, rfl⟩
theorem rep {S : (σ → ℂ) × ℂ → Prop} (h : bounded_automorphy_condition R S) {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (e : ∀ w, S w → w.2 = eval w.1 P) :
    ∃ Q : MvPolynomial σ Alg_100, ZeroFreePolydisc (A 19 R) Q ∧ Q.support ⊆ P.support ∧ ∀ w, S w → w.2 = aeval w.1 Q := by
  classical
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨s⟩
  have c : ScaleDominates (coordinate_row_pairing b) (Fintype.card P.support) 2 := ⟨(support_card_and_exponents_le d).1.trans (o097893 (coordinate_row_pairing b) _ 2)⟩
  have := fun m x => (⟨(support_card_and_exponents_le d).2 m x⟩ : ScaleDominates (coordinate_row_pairing b) _ 0)
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) h).comp
  obtain ⟨κ, u, v⟩ := (valuation_parameter_of_projector (extend_rational_matrix_algebra b 2) (dimension_le_of_card_le c.le) (j := 12) (c := fun m => P.coeff m.1)
    (S := fun κ : P.support → ℂ => ∀ w, S w → w.2 = ∑ m, κ m * ∏ x, w.1 x ^ m.1 x) (expression_bound_condition_mono (quotient_mem_of_not_exceptional (coordinate_row_pairing b) 14) (weighted_polynomial_submodule_of_lattice_pairs 12 2 R).ge) fun w y => by
      rw [e w y, eval_eq', ← Finset.sum_coe_sort]).1
  have g : ∀ m, (∑ x : P.support, monomial x.1 (κ x)).coeff m = if o : m ∈ P.support then κ ⟨m, o⟩ else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with o
    · rw [Fintype.sum_eq_single (⟨m, o⟩ : P.support) fun x y => if_neg (mt Subtype.ext y), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg fun y : x.1 = m => o (y ▸ x.2)
  have g' : (∑ x : P.support, monomial x.1 (κ x)).support ⊆ P.support := fun m y => by_contra fun o => mem_support_iff.1 y ((g m).trans (dif_neg o))
  obtain ⟨Q, y, z⟩ := lift (n := A 19 R) ⟨le_growth_of_le _ ((totalDegree_le_of_support_subset g').trans d), fun m => by
    rw [g]; split_ifs with o; exacts [is_dependent_over_set_mono_1 (v (⟨m, o⟩, ())) (weighted_polynomial_submodule_of_lattice_pairs 17 2 R).le, zero_is_dependent (exists_rescaled_parameter_bounds (extend_rational_matrix_algebra b 19))]⟩
  refine ⟨Q, y, support_map_of_injective Q (algebraMap Alg_100 ℂ).injective ▸ z ▸ g', fun w o => ?_⟩
  rw [u w o, ← aeval_map_algebraMap ℂ, z]
  simp [aeval_monomial, Finsupp.prod_fintype]
theorem valuation_comparison_divisibility_consequence (fl : mul_vec_preimage_with_coefficients_in_set) {μ : Type} (t : Fintype.card τ ≤ R) {M : Matrix μ τ (MvPolynomial σ Alg_100)} (h : ∀ i j, ZeroFreePolydisc R (M i j)) :
    Ab (A 3 R) fun _ V => ∀ L : IntermediateField ℚ ℂ, (∀ z, is_dependent_over_set R z → z ∈ L) → ∀ x, (∀ i a, (((M *ᵥ x) i).coeff a).1 ∈ V ∧
      (((M *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L := fun p hp l V v L c x u => by
  have e : M.map (map (algebraMap Alg_100 ℂ)) *ᵥ (map (algebraMap Alg_100 ℂ) ∘ x) = fun i => map (algebraMap Alg_100 ℂ) ((M *ᵥ x) i) :=
    funext fun i => (RingHom.map_mulVec ..).symm
  obtain ⟨y, f, g⟩ := fl σ μ τ R (M.map (map (algebraMap Alg_100 ℂ))) b s t (fun i j => zero_free_polydisc_of_coeff_dependent.2 (h i j)) p hp l V v _ fun i a => by rw [e, coeff_map]; exact (u i a).1
  exact van_200 V (L.toSubfield.comap (algebraMap Alg_100 ℂ)) (fun i j a => c _ (dependent_map _ ((h i j).2 a))) (fun i a => (u i a).2) g (f.trans e)

end PolynomialMethods.K.R
