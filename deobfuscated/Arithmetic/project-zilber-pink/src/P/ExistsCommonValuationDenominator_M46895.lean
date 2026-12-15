import P.DefinableCoordinateBounds_M03105
import P.IsAlgebraicOfMemAdjoin_M31649

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.ArithmeticPlaces
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.K RankedValueSpace.X PolynomialIdeal_4 IsLocalRing
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over)
open growth_subalgebra (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)

section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U V : RingExtensionWithParameters p W m} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l}
theorem exists_bounded_tensor_extension (w : FourierJacobiConditions p W) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) (el : polynomial_integrality_principle) {π} (a : SurjectiveParabolicLieEndomorphism U V π) (group_action_of_lie_data : π.Finite) {𝒪 : Set (V.S →+* W)} {y} (s : y ∈ U.FilteredRationalSection)
    (h : ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z (π f)) → (p : W) ∣ y f) : ∃ z ∈ V.FilteredRationalSection, z.comp π = y ∧ ∀ f, (∀ z ∈ 𝒪, (p : W) ∣ z f) → (p : W) ∣ z f := by
  algebraize [π]
  have := w.2.2.1.isPrime
  obtain ⟨Q, q, hq, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral ((differential_lie_comparison_reindex p W).comap y) (⨅ z ∈ 𝒪, (differential_lie_comparison_reindex p W).comap z) fun f k =>
    mem_span_singleton.2 (h f fun z o => mem_span_singleton.1 (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 k z) o))
  obtain ⟨𝔪, homogeneous_relation_matrix, le⟩ := Q.exists_le_maximal hq.ne_top
  obtain ⟨z, sz, rfl⟩ := (eval_sum_smul_basis p W m V w).2.2.1 𝔪 homogeneous_relation_matrix
  obtain ⟨z', ⟨u, v⟩, -⟩ := el p _ _ W π w.1 V.pad ((spe_100 p W m U w).1 V π a) _ w.2.1.2 (mem_span_singleton_self _) y ((mk _).comp z)
    (RingHom.ext fun f => Ideal.Quotient.eq.2 (by
      have : z (π _) ∈ differential_lie_comparison_reindex p W := le (e.ge (show y (f - U.j (y f)) ∈ differential_lie_comparison_reindex p W by
        rw [map_sub, show y (U.j _) = _ from DFunLike.congr_fun s _]; exact (sub_self (y f)).symm ▸ zero_mem _))
      rwa [map_sub, map_sub, show z (π (U.j _)) = _ from DFunLike.congr_fun ((a.sec_103 z).trans sz) _] at this))
  exact ⟨z', (a.sec_103 z').symm.trans (v ▸ s), v, fun f k => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun u f).trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (q (Ideal.mem_iInf.2 fun z => Ideal.mem_iInf.2 fun o =>
      mem_span_singleton.2 (k z o)))))))⟩
theorem exists_common_valuation_denominator (δ : growth_subalgebra.binary_lie_comparison_property.SeparatedWeightBounds H A) {π g : transform_compatible n A} (h : ∀ y, Commute π (ad H.L A y)) (m : g ∈ G H ⊤ ⊤) : Commute π g := by
  refine growth_subalgebra.binary_lie_comparison_property.group_generator_induction (P := Commute π) (fun u _ => Matrix.ext fun a b => ?_) (fun i _ _ a _ => ((Commute.one_right π).add_right
    ((h _).smul_right a)).add_right (((h _).pow_right 2).smul_right _)) (fun _ _ => Commute.mul_right) m
  rw [growth_subalgebra.binary_lie_comparison_property.exists_uniform_fixed_space_bounds, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a = H.wt b
  · rw [c]
  obtain ⟨k, c⟩ := Function.ne_iff.1 c
  obtain ⟨y, e⟩ := δ.paired_bounds_of_parity_reduction (growth_subalgebra.coefficient_commutator_identity (Pi.single k 1))
  have := congrFun₂ (e ▸ h y).eq a b
  simp only [growth_subalgebra.coefficient_bound_of_algebraic_independence, mul_diagonal, diagonal_mul, dotProduct_single, mul_one] at this
  rw [(δ.sep a b k (sub_ne_zero.2 c)).mul_right_eq_zero.1 (show _ * π a b = 0 by push_cast; linear_combination -this), mul_zero, mul_zero]
end

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' M : ℕ} {a : OrthogonalParitySystem e L} {c : OrthogonalParitySystem e L'} {θ : transform_compatible D.n ℚ}
  {y : complex_coordinate_condition D.n ℝ} {E : OrthogonalTripotentDecomposition e}
theorem intertwining_or_congruence_of_theta {S} (h : integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 S θ) : int_102 D p θ := let ⟨j, h⟩ := h.1
  ⟨_, (((prod_vars_is_homogeneous (p := p)).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.matrix_specialization_of_nonzero_coord.2.2.1)).symm).pow_left j, h⟩
theorem eq_of_unit_pairing (eps : mv_polynomial_integrality_condition_1) (ha : a ∈ e.𝒜 L) : ∃ (n : ℕ) (u v : Fin n → a.R), (∀ x : a.R →+* e.w.V, IsUnit (∑ l, x (u l) * x (v l))) ∧
    ∀ x x' y E E', a.power_series_evaluation_condition x y E → a.power_series_evaluation_condition x' y E' → IsUnit (∑ l, x (u l) * x' (v l)) → x = x' := by
  obtain ⟨i, f, co, -⟩ := e.integral_matrix_bound_data.fn L a ha
  obtain ⟨h, m, exists_unique_adic_variable_lift⟩ := e.integral_matrix_bound_data.eta L a ha i f co
  obtain ⟨n, u, v, s, t⟩ := eps _ _ _ exists_unique_adic_variable_lift
  choose u' hu using fun l => Ideal.Quotient.mk_surjective (u l)
  choose v' wed_100 using fun l => Ideal.Quotient.mk_surjective (v l)
  let r : (a.R →+* e.w.V) → a.R ⧸ differential_lie_comparison_reindex p a.R →+* ResidueField e.w.V := fun x =>
    Ideal.quotientMap _ x (span_singleton_le_comap x (map_natCast x p ▸ prime_mem_maximal_ideal_1 e.toLoc))
  have k : ∀ x x' : a.R →+* e.w.V, residue _ (∑ l, x (u' l) * x' (v' l)) = ∑ l, r x (u l) * r x' (v l) := fun x x' => by
    simp only [map_sum, map_mul, ← hu, ← wed_100]; rfl
  refine ⟨n, u', v', fun x => (residue_ne_zero_iff_isUnit _).1 (by
    rw [k]; simp only [← map_mul (r x), ← map_sum (r x)]; rw [s, map_one]; exact one_ne_zero), fun x x' y E E' o o' z => sta_101 o' o (fun g => ?_) |>.symm⟩
  have b : Set.EqOn (r x) (r x') (Set.range fun j => mk _ (f j)) := Set.forall_mem_range.2 fun j =>
    congrArg (residue _) (Subtype.ext (((co _ _ _ o).2 j).trans ((co _ _ _ o').2 j).symm))
  exact Ideal.Quotient.eq.1 (sub_eq_zero.1 ((k x x' ▸ z.map (residue _)).mul_right_eq_zero.1 (t _ (r x) (r x') (RingHom.ext fun g =>
    RingHom.eqOn_set_closure (Set.insert_subset (congrArg (fun u : _ˣ => u⁻¹.1) (Units.ext (RingHom.eqOn_set_closure b m) :
      Units.map (r x).toMonoidHom h = Units.map (r x').toMonoidHom h)) b) g.2) (mk _ g))))
variable (a) in
def FilteredSectionBounds (ξ : a.R →+* e.w.V) (θ : transform_compatible D.n ℚ) : Prop := ∃ ω Γ, IsUnit (ξ ω) ∧ valuation_transform_condition e.H ⊤ Γ ∧ ∀ x y E, a.power_series_evaluation_condition x y E → trdeg_of_independent_coordinate_polynomials θ y = y → IsUnit (x ω) →
  E * intermediate_field_of_polynomial_hypotheses θ = (Γ.map x).map e.w.V.subtype * E
theorem intertwine_inverse_product (g : GL (Fin e.s.N) c.R) {x : c.R →+* e.w.V} {Γ : transform_compatible e.s.N c.R} (h : (g.1.map x).map e.w.V.subtype * E * intermediate_field_of_polynomial_hypotheses θ =
    (Γ.map x).map e.w.V.subtype * E) : E * intermediate_field_of_polynomial_hypotheses θ = ((g⁻¹.1 * Γ).map x).map e.w.V.subtype * E := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, map_inv_mul_eq_one, map_mul_eq_one_1,
    Matrix.one_mul]
namespace BoundedAdicLifting
variable (κ : BoundedAdicLifting e)
include κ
theorem deep (eps : mv_polynomial_integrality_condition_1) (i : integral_matrix_polynomial_bound.admissible_real_coordinates e.w 𝒞 y) {s : Set (transform_compatible D.n ℚ)} (f : s.Finite) : (∀ θ ∈ s, int_102 D p θ ∧ trdeg_of_independent_coordinate_polynomials θ y = y) →
    ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ ξ E, a.power_series_evaluation_condition ξ y E ∧ ∀ θ ∈ s, FilteredSectionBounds a ξ θ := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact fun _ => let ⟨a, m, ξ, E, o⟩ := e.integral_matrix_bound_data.cover 1 y (Nat.coprime_one_left p) i
      ⟨1, Nat.coprime_one_left p, a, m, ξ, E, o, fun _ h => h.elim⟩
  | insert _ _ ih =>
    rw [Set.forall_mem_insert]
    rintro ⟨h, h'⟩
    obtain ⟨M, scaled_observable_family, a, ha, ξ, E, o, q⟩ := ih h'
    obtain ⟨M', c', c, hc, η, g, η', g', ζ, E', o₁, o₂, rfl, e₂, option_equiv_left_rename_some⟩ := κ.is_unit_of_specialized_block_matrix scaled_observable_family ha o h.1 h.2
    have gi := inv_eq_right_inv g.mul_inv ▸ eval_fixed_of_mem (valuation_transform_of_over o₁)
    refine ⟨M', c', c, hc, ζ, E', option_equiv_left_rename_some, Set.forall_mem_insert.2 ⟨?_, fun θ m => ?_⟩⟩
    · obtain ⟨n, u, v, s, t⟩ := eq_of_unit_pairing eps ha
      have k : ∀ x : c.R →+* e.w.V, x (∑ l, η (u l) * η' (v l)) = ∑ l, x.comp η (u l) * x.comp η' (v l) := by simp
      refine ⟨∑ l, η (u l) * η' (v l), _, by rw [k, e₂]; exact s _, siegel_arithmetic_action_mul gi (valuation_transform_of_over o₂), fun x y E o f z => intertwine_inverse_product g ?_⟩
      obtain ⟨E₂, w, w'⟩ := polynomial_transform_eq_1 κ.binary_cubic_covariant_holds exi_119 o₂ o
      have r := power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds exi_119 o₁ o
      rw [f] at w
      rw [t _ _ _ _ _ r w (k x ▸ z)] at r
      rw [← w', power_series_evaluation_unique_1 κ.binary_cubic_covariant_holds exi_119 w r]
    obtain ⟨ω, Γ, u, b, t⟩ := q θ m
    exact ⟨η ω, _, u, siegel_arithmetic_action_mul gi (siegel_arithmetic_action_mul (map_aeval_matrix b η) (valuation_transform_of_over o₁)), fun x y E o f z => intertwine_inverse_product g (by
      rw [t _ _ _ (power_series_evaluation_comp_1 κ.binary_cubic_covariant_holds exi_119 o₁ o) f z, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]; rfl)⟩
theorem faithful_killing_representation {w : e.W} (h : IsUnit (e.ι w)) : ¬ (p : e.W) ∣ w := fun d => prime_mem_maximal_ideal_1 e.toLoc (isUnit_of_dvd_unit (prime_dvd_map e.ι d) h)
end BoundedAdicLifting

end finite_scale_index.period_coordinate_list.ArithmeticPlaces
