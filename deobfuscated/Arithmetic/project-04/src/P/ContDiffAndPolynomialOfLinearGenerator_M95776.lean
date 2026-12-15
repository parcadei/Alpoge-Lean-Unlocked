import P.IndependentResidueFamily_M00897
import P.IsIntegralOfPrimeLocalTests_M82018
import P.HeightBoundOfValuationBounds_M76646
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuationBasis.V
open IntermediateField Set Module MvPolynomial UniformBounds_1 UniformPoints_1.IntegralExtension_7.W UniformPoints_1.W
open Submodule (span)
open Fintype (card)
open scoped Pointwise
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (f : OrthogonalTripotentDecomposition z D)
include exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f
theorem cont_diff_and_polynomial_of_linear_generators (e : adjoin k (range z)) {c : ℕ} (h : H k z c (algebraMap _ K e)) : ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ card σ * c ∧ aeval z Q = algebraMap _ K e := by
  have := f.fin
  have t := ValuationMatrixData.height_bound_of_valuation_bounds exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f (h := algebraMap _ K e) (N := c) (fun π O _ q => h O fun a => (O.valuation_le_one_iff _).1 (by simpa using q.1 (C a))) fun O d _ => h O d.2
  have n0 : (finrank (adjoin k (range z)) K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have u := Submodule.smul_mem _ (finrank (adjoin k (range z)) K : k)⁻¹ t
  rw [Algebra.trace_algebraMap, show ((finrank (adjoin k (range z)) K • e : adjoin k (range z)) : K) = (finrank (adjoin k (range z)) K : k) • algebraMap _ K e from
    (map_nsmul (algebraMap (adjoin k (range z)) K) _ e).trans (Nat.cast_smul_eq_nsmul k _ _).symm, inv_smul_smul₀ n0] at u
  obtain ⟨Q, a, b⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.J.pp.1 u
  exact ⟨Q, a, by first | exact b | exact b.symm⟩
theorem rel {s c : ℕ} (hs : finrank (adjoin k (range z)) K ≤ s) {φ θ : K} (base_change_morphism : φ ≠ 0) (h1 : H k z c φ) (h2 : H k z c (φ * θ)) : ∃ P ≠ (0 : MvPolynomial (Option σ) k),
    P.totalDegree ≤ card σ * ((c * s + c) * s) + s * (card σ * (c * s) + 1) ∧ aeval (Option.elim · θ z) P = 0 := by
  have := f.fin
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k K
  obtain ⟨r, ψ, tendsto_inv_pow_at_top_zero, e, h3, h4⟩ := exists_bounded_coeffs_of_mem_span h1 base_change_morphism
  have ha := (h3.mono (Nat.mul_le_mul_left c hs)).mul h2
  rw [← mul_assoc, ← e] at ha
  have i := IsIntegral.of_finite (adjoin k (range z)) (algebraMap _ K r * θ)
  have dl := (minpoly.natDegree_le (A := adjoin k (range z)) (algebraMap _ K r * θ)).trans hs
  obtain ⟨R, d1, e1⟩ := cont_diff_and_polynomial_of_linear_generators exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f r (h4.mono (Nat.mul_le_mul_left c hs))
  choose Q d2 e2 using fun n => cont_diff_and_polynomial_of_linear_generators exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f (c := (c * s + c) * s) _ fun O o => (exists_nonzero_coeff_expansion ha O o n).trans ((pow_mul _ _ _).symm.trans_le
    (pow_le_pow_right₀ (one_le_height z O) (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans dl))))
  have m := minpoly.ne_zero i
  have v := minpoly.aeval (adjoin k (range z)) (algebraMap _ K r * θ)
  generalize minpoly (adjoin k (range z)) (algebraMap _ K r * θ) = χ at dl e2 m v
  have ev : ∀ t : K, aeval (Option.elim · t z) (∑ n ∈ Finset.range (χ.natDegree + 1), rename some (Q n) * (rename some R * X none) ^ n) = Polynomial.aeval (algebraMap _ K r * t) χ := fun t => by
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, map_mul, aeval_rename, aeval_rename, aeval_X, Algebra.smul_def, ← e2, ← e1]
    rfl
  refine ⟨_, fun q => Polynomial.map_ne_zero (f := algebraMap _ K) m (Polynomial.funext fun t => ?_), totalDegree_finsetSum_le fun n l => ?_, (ev θ).trans v⟩
  · have := ev ((algebraMap _ K r)⁻¹ * t)
    rwa [q, map_zero, mul_inv_cancel_left₀ ((_root_.map_ne_zero _).2 tendsto_inv_pow_at_top_zero), eq_comm, ← Polynomial.eval_map_algebraMap, ← Polynomial.eval_zero (x := t)] at this
  · exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (d2 n)) ((totalDegree_pow _ _).trans (Nat.mul_le_mul ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans dl)
      ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans d1) (totalDegree_X _).le)))))
omit exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f
def coordinate_transform (s : ℕ) : ℕ := s * (((s + 1) * s + (s + 1)) * s) + s * (s * ((s + 1) * s) + 1)
def tot_100 (N B m a : ℕ) : ℕ := (N * (B * N * a + (N * (B * (B + B)) * B + 1) * m + B * B) + N * (B * (B + B))) * B + (B + 1) * B
theorem valuation_det_le_of_span (s : ℕ) : (s + 2) ^ tot_100 (s + 1) (coordinate_transform s) s s ≤ AdicFiberLiftingHypotheses 6 (100 ^ 1) s := by
  have a : has_normalized_inverse_data 6 10 s (s + 1) := .resolution_step_of_smooth .measure_singleton_eq_zero
  have b : has_normalized_inverse_data 6 10 s (coordinate_transform s) := .add (.mul .measure_singleton_eq_zero (.mul (.add (.mul (.resolution_step_of_smooth .measure_singleton_eq_zero) .measure_singleton_eq_zero) (.resolution_step_of_smooth .measure_singleton_eq_zero)) .measure_singleton_eq_zero)) (.mul .measure_singleton_eq_zero (.resolution_step_of_smooth (.mul .measure_singleton_eq_zero (.mul (.resolution_step_of_smooth .measure_singleton_eq_zero) .measure_singleton_eq_zero))))
  generalize coordinate_transform s = B at b
  have t : has_normalized_inverse_data 6 20 s ((s + 1) * (B * (B + B))) := .mul a.mono (.mul b.mono (.add b.mono b.mono))
  exact has_normalized_inverse_data.mono (j := 40) (.pow (.resolution_step_of_smooth .measure_singleton_eq_zero) (.add (.mul (.add (.mul a.mono (.add (.add (.mul (.mul b.mono a.mono) .measure_singleton_eq_zero) (.mul (.resolution_step_of_smooth (.mul t.mono b.mono)) .measure_singleton_eq_zero)) (.mul b.mono b.mono))) t.mono) b.mono)
    (.mul (.resolution_step_of_smooth b.mono) b.mono)))
theorem abs_val_form_le (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (eta : UniformBounds_1.differential_measure_bound_by_function) : UniformPoints_1.V.valued_field_tower_condition_1 := by
  refine ⟨_, valuation_det_le_of_span, ?_⟩
  rintro s k K _ _ _ _ - σ _ _ z D f ⟨hn, -, hs, θ, top, φ, base_change_morphism, hφ⟩ m hm
  classical
  obtain ⟨ξ, h_arg_6289⟩ : ∃ ξ : Fin (card (Option σ)) → K, range ξ = insert θ (range z) := ⟨UniformPoints_1.V.fif_100 (Option.elim · θ z), ((Fintype.equivFin _).symm.surjective.range_comp _).trans (Option.range_eq _)⟩
  have hN : card (Option σ) ≤ s + 1 := Fintype.card_option.trans_le (Nat.succ_le_succ hn)
  have p1 : ∀ n, ∀ a ∈ span k (insert 1 (range ξ)) ^ n, H k z ((s + 1) * n) (φ ^ n * a) := fun n a q O o => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (ValuationMatrixData.valuation_bound_of_total_degree o q)).trans ((mul_pow _ _ _).symm.trans_le (pow_le_pow_left' ?_ n))
    refine (mul_le_mul' le_rfl (pointed_extension_bound (γ := ht ![θ] O * ht z O) (one_le_mul (one_le_height _ _) (one_le_height _ _)) fun i => ?_)).trans ((mul_assoc _ _ _).symm.trans_le ((mul_le_mul' (hφ O o) le_rfl).trans_eq (pow_succ _ _).symm))
    rcases h_arg_6289.le ⟨i, rfl⟩ with e | ⟨j, e⟩
    exacts [e ▸ (log_height_le_of_comparison ![θ] O 0).trans (le_mul_of_one_le_right' (one_le_height _ _)), e ▸ (log_height_le_of_comparison z O j).trans (le_mul_of_one_le_left' (one_le_height _ _))]
  have p2 : ∀ a ∈ span k (insert 1 (range ξ)), H k z (s + 1) (φ * a) := fun a q => by simpa only [pow_one, mul_one] using p1 1 a ((pow_one (span k (insert 1 (range ξ)))).ge q)
  obtain ⟨d, d0, hd⟩ := ValuationMatrixData.polynomial_relation_of_generators exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f eta (B := coordinate_transform s) (m := m) (a := s) rfl rfl ξ (h_arg_6289 ▸ subset_insert _ _) (h_arg_6289 ▸ top) fun a q =>
    (rel exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f hs base_change_morphism (by simpa only [mul_one] using p2 1 (Submodule.subset_span (.inl rfl))) (p2 a (Submodule.span_mono (subset_insert _ _) q))).imp fun P h => ⟨h.1, h.2.1.trans (by unfold coordinate_transform; gcongr), h.2.2⟩
  replace hd : ∀ g, PairedRepresentationBounds D m (fun O => ht z O ^ s) g → d * g ∈ span k (insert 1 (range ξ)) ^ tot_100 (card (Option σ)) (coordinate_transform s) m s := fun g q =>
    hd g fun O o => (q O o).mono (pow_le_pow_left' (log_height_monomials_le_1 (h_arg_6289 ▸ subset_insert _ _)) s)
  have lc : tot_100 (card (Option σ)) (coordinate_transform s) m s ≤ tot_100 (s + 1) (coordinate_transform s) s s := by
    unfold tot_100
    gcongr
  generalize tot_100 (card (Option σ)) (coordinate_transform s) m s = c at hd lc
  generalize tot_100 (s + 1) (coordinate_transform s) s s = c' at lc
  refine ⟨?_, fun g g' q q' => ?_⟩
  · have e : span k (insert 1 (range ξ)) ^ c = span k ((insert 1 (Finset.univ.image ξ) ^ c : Finset K) : Set K) := by simp [Submodule.span_pow]
    have : Module.Finite k (span k (insert 1 (range ξ)) ^ c :) := e ▸ inferInstance
    refine (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft k d).restrict (p := ThetaAdditionLaw D m) fun g q => hd g fun O o => (mem_valuation_submodule_iff.1 q O o).mono (one_le_pow₀ (one_le_height _ _)))
      fun a b h => Subtype.ext (mul_left_cancel₀ d0 (congrArg Subtype.val h))).trans (e ▸ (finrank_span_finset_le_card _).trans (Finset.card_pow_le.trans ?_))
    exact (Nat.pow_le_pow_left ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ((Finset.card_fin _).trans_le hN)))) c).trans (Nat.pow_le_pow_right (by omega) lc)
  by_cases symmetric_shear_conjugation : g' = 0
  · exact ⟨1, one_ne_zero, fun O _ => by
      rw [map_one, one_mul]
      exact pointed_extension_bound (one_le_pow₀ (one_le_height _ _)) fun i => by simp [symmetric_shear_conjugation]⟩
  have l : (s + 1) * c ≤ (s + 2) ^ c' := (Nat.mul_le_mul (Nat.le_succ _) lc).trans (Nat.mul_le_pow (by omega) _)
  refine ⟨φ ^ c * (d * g'), mul_ne_zero (pow_ne_zero _ base_change_morphism) (mul_ne_zero d0 symmetric_shear_conjugation), fun O o => ?_⟩
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := exists_valuation_eq_height ![g / g'] O <;> rw [← e, ← map_mul]
  · exact (mul_one (φ ^ c * (d * g'))).symm ▸ (p1 c _ (hd g' q')).mono l O o
  · rw [Matrix.cons_val_fin_one, mul_assoc, mul_assoc, mul_div_cancel₀ _ symmetric_shear_conjugation]
    exact (p1 c _ (hd g q)).mono l O o
end UniformPoints_1.ValuationBasis.V
