import P.CompressedLinearCombination_M54629

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding has_normalized_inverse_data Int_100 ist_100)
open SiegelGeometry.weighted_degree_sequence_condition.I (polynomial_bounds_prod)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem dimension_bound_of_coordinate_transform {F : Type} [Field F] {I : ExtendedLieSubalgebraData g r M m} {C X D : ℕ} {ξ : Fin m → F} {t : coordinate_transform_condition g r M} (h : Is I C X ξ t)
    {Q : MvPolynomial (Fin m) ℤ} (sQ : ClosedProjectiveEmbedding Q X (2 ^ X)) (hD : 2 * (X * X) + 2 * X + 1 + Fintype.card (is_admissible_complex_matrix g r M) ≤ D)
    (b : Bool) : ∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, ∃ f, ClosedProjectiveEmbedding f D (2 ^ D) ∧
      ξ (cond b I.u' I.u c) * aeval ξ f = cond t.isLeft 1 (ξ I.z * aeval ξ Q) ^ X := by
  classical
  have x := ClosedProjectiveEmbedding.X (σ := Fin m)
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨U, h1, fun c hc => ⟨_, ((x (cond b I.χ' I.χ)).mul (polynomial_bounds_prod (U.erase c) (cond b I.u' I.u))).mono
      (by have := Finset.card_le_univ (U.erase c); omega) (by simpa using ist_100 D), ?_⟩⟩
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    rw [mul_left_comm, Finset.mul_prod_erase U (fun c => ξ (cond b I.u' I.u c)) hc]
    cases b
    exacts [h2.trans (one_pow X).symm, h3.trans (one_pow X).symm]
  · obtain ⟨-, h2, h3, -, h5, -, h7, ⟨U, h_loc_9582, h_loc_102⟩, -⟩ := h
    refine ⟨U, h_loc_9582, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := h7 c (Finset.disjoint_left.1 h_loc_102 hc)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h3 c)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    have := h3 (none, c₁)
    refine ⟨_, (((((x (I.u c)).pow s).mul (x (I.ρ' c))).mul ((x I.z).pow k)).mul (sQ.pow X)).mono (by omega)
      (by simpa using ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).pow (le_refl X)).le (b := D) (by omega)), ?_⟩
    have spe_100 : ξ (cond b I.u' I.u c) = ξ (I.u c) := by cases b; exacts [rfl, h5 c]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, spe_100, Sum.isLeft_inr, cond_false, mul_pow]
    rw [hs, pow_succ] at e1
    have finite_prime_condition_of_max_valuation_diff : ξ I.z ^ X = ξ I.z ^ a c * ξ I.z ^ k := by rw [← pow_add, ← hk]
    rw [finite_prime_condition_of_max_valuation_diff]
    linear_combination ξ (I.ρ' c) * ξ I.z ^ k * aeval ξ Q ^ X * e1 + ξ I.z ^ a c * ξ I.z ^ k * aeval ξ Q ^ X * e2

theorem polarized_tail_abs_le {L : ℕ} {a : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData L a) (j : Fin r) : |a (.inr (Fin.natAdd g j))| ≤ 4 * L := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : b (.inr (Fin.natAdd g j)) = μ ∨ b (.inr (Fin.natAdd g j)) = 0 := by
    have h := h2 j
    have : exi_110 o j = 1 ∨ exi_110 o j = 0 := by
      cases o with
      | none => exact .inr rfl
      | some p => exact ite_eq_or_eq _ _ _
    rcases this with e | e <;> rw [e] at h
    exacts [.inl (by exact_mod_cast h.trans (mul_one _)), .inr (by exact_mod_cast h.trans (mul_zero _))]
  rw [h3, abs_mul]
  rcases this with e | e <;> rw [e]
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · simp
theorem sum_abs_period_tail_le {L : ℕ} {a : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => polarized_tail_abs_le h j
theorem polarized_nat_smul {L : ℕ} {a : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData L a) (q : ℕ) : PolarizedPeriodData (q * L) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => by simp [h2, mul_assoc]⟩, fun j => by simp [h3, mul_left_comm]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)

theorem shift {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F} (S : ExtendedEvenThetaRelations h ζ u) (d d' : ℤ)
    {a b : IntegralLieBracketBasis (g + r)} (h1 : ∀ j, a (.inr (Fin.natAdd g j)) = b (.inr (Fin.natAdd g j)))
    (h2 : ∀ i, 2 * h * d' ∣ thi_100 a i - thi_100 b i) (h3 : ∀ j, d ∣ a (.inl (Fin.natAdd g j)) - b (.inl (Fin.natAdd g j))) :
    ∃ n n', u a = ζ (d * n + 2 * h * d' * n') * u b := by
  choose η hη using h2
  choose k hk using h3
  obtain ⟨n, hn⟩ := exists_phase_of_lattice_shift S d k (b + (2 * h) • det_rename_update_eq_update_row (d' • η))
  refine ⟨n, 2 * h * d' * exists_combined_theta_data η + map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row η) b, Eq.trans (congrArg u ?_) (hn.trans ?_)⟩
  · refine ext_of_block_eq (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => by simp [low, h1]
    · simpa [thi_100, low, Pi.single_apply, rational_vector_condition_add_1, mul_assoc, sub_eq_iff_eq_add'] using hη (.inl i)
    · simpa [thi_100, low, mul_assoc, sub_eq_iff_eq_add'] using hη (.inr i)
    · simpa [low, Pi.single_apply, sub_eq_iff_eq_add'] using hk i
  · rw [S.eve_101, ← mul_assoc, ← S.pure.normalized_inverse_data_add_1, ArithmeticMatrixTheory.combine_theta_smul, extend_zsmul, ArithmeticMatrixTheory.linearized_chart_zsmul_left]
    congr 2; ring

abbrev IsRationalIsomorphismWithDenominators (g r L : ℕ) := (power_series_order_ideal g → Fin (4 * L)) × (Fin r → Fin (8 * L + 1))
def exists_polynomial_circuit_coefficients {L : ℕ} (d : IsRationalIsomorphismWithDenominators g r L) : IntegralLieBracketBasis (g + r) := up (fun j => (d.2 j : ℕ) - 4 * L) + det_rename_update_eq_update_row fun i => ((d.1 i : ℕ) : ℤ)
theorem exists_polarized_phase {F : Type} [CommRing F] {L : ℕ} (hL : 0 < L) {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F} (S : ExtendedEvenThetaRelations (2 * (L : ℤ)) ζ u)
    {a : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData L a) : ∃ (d : IsRationalIsomorphismWithDenominators g r L) (k : ℤ), PolarizedPeriodData L (exists_polynomial_circuit_coefficients d) ∧ u a = ζ k * u (exists_polynomial_circuit_coefficients d) := by
  have h0 : (0 : ℤ) < 4 * L := by omega
  have : ∀ i, ∃ b : Fin (4 * L), 2 * (2 * (L : ℤ)) * 1 ∣ thi_100 a i - (b : ℕ) := fun i => by
    have p := Int.emod_nonneg (thi_100 a i) h0.ne'
    have q := Int.emod_lt_of_pos (thi_100 a i) h0
    refine ⟨⟨(thi_100 a i % (4 * L)).toNat, by omega⟩, thi_100 a i / (4 * L), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (thi_100 a i) (4 * L)
  choose b hb using this
  have : ∀ j, ∃ c : Fin (8 * L + 1), a (.inr (Fin.natAdd g j)) = (c : ℕ) - 4 * L := fun j => by
    have := abs_le.1 (polarized_tail_abs_le h j)
    exact ⟨⟨(a (.inr (Fin.natAdd g j)) + 4 * L).toNat, by omega⟩, by simp only; omega⟩
  choose c hc using this
  have e : ∀ j, a (.inr (Fin.natAdd g j)) = exists_polynomial_circuit_coefficients (b, c) (.inr (Fin.natAdd g j)) := fun j => by simp [exists_polynomial_circuit_coefficients, up, hc]
  obtain ⟨n, n', hn⟩ := shift S 1 1 e (fun i => by have := hb i; cases i <;> simpa [exists_polynomial_circuit_coefficients, up, thi_100] using this) fun _ => one_dvd _
  exact ⟨(b, c), _, h.imp fun _ h => ⟨h.1, fun j => e j ▸ h.2 j⟩, hn⟩

abbrev ideal_tuple_condition (g r M l : ℕ) := Fin (8 * M ^ 2) × (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → Fin (32 * l ^ 2))
open Classical in
def exists_ring_maps_with_nilpotent_images {l : ℕ} (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (d : ideal_tuple_condition g r M l) (a : IntegralLieBracketBasis (g + r)) : ℂ := galois_equivariant_correspondence_growth.dou_100 M ^ d.1.1 *
  lattice_span_locus_mono l c₀ T fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a) i
theorem theta_evaluation_galois_compatibility (uniform_points_of_local_bounds_2 : local_valuation_hypothesis_4) (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) {l : ℕ} (lv : Lw g M) (analytic_at_of_local_condition : 0 < l) {c₀ : FiniteRelationWitnesses g M} {T : WittCoordinateLift (g + r)}
    (h : T ∈ theta_coordinate_value_pow_four_transform g r) (n0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (galois_equivariant_correspondence_growth.dou_100 M) = galois_equivariant_correspondence_growth.dou_100 M)
    (hr : ∀ c, σ (F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c) :
    ∃ d : ideal_tuple_condition g r M l, ∀ a, σ (lattice_span_locus_mono l c₀ T a) = exists_ring_maps_with_nilpotent_images c₀ T d a := by
  classical
  have M0 := level_pos lv
  have eip_100 : 0 < 8 * M ^ 2 := by positivity
  have local_property_of_uniform_presentations : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, mk, k, hk⟩ := uniform_points_of_local_bounds_2 g r M lv σ c₀ T h T h n0 z hr
  have map_zeta_ratio_inv_action : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2) = 1 := by rw [galois_equivariant_correspondence_growth.dou_100]; exact_mod_cast (MatrixSpecialization.ex_one_div_is_primitive_root eip_100).pow_eq_one
  replace hk := (hk l _ local_property_of_uniform_presentations dvd_rfl).2
  have row := mk.row (32 * l ^ 2)
  generalize u _ = A at hk row
  have exi_122 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  let d : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → Fin (32 * l ^ 2) := fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (exi_122 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨(⟨_, Nat.mod_lt k eip_100⟩, d), fun a => ?_⟩
  rw [hk, exists_ring_maps_with_nilpotent_images, ← pow_eq_pow_mod k map_zeta_ratio_inv_action]
  have cg := MatrixSpecialization.dvd_mul_vec_sub (K := 32 * l ^ 2) (A := A) (B := Matrix.of fun i j => ((d (i, j)).1 : ℤ)) (fun i j => by
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (exi_122 _)]
    exact Int.dvd_self_sub_emod) a
  have e : 2 * (2 * (l : ℤ)) * (8 * l) = (32 * l ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨n, n', hn⟩ := shift (even_theta_relations_double auxiliary_polynomial_substitution_1 analytic_at_of_local_condition c₀ h n0) (32 * l ^ 2 : ℕ) (8 * l) (a := A *ᵥ a)
    (b := fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i)
    (fun j => by rw [if_pos ⟨j, rfl⟩]; change A _ ⬝ᵥ a = _; rw [row, single_dotProduct, one_mul])
    (fun i => by
      rw [e, thi_100, thi_100, Function.comp_apply, Function.comp_apply, if_neg (by cases i <;> simp [rational_vector_condition_add_1])]; exact cg _)
    fun j => by rw [if_neg (by simp)]; exact cg _
  rw [hn, e, ← mul_add, ArithmeticMatrixTheory.theta_nat_mul (even_theta_relations_double auxiliary_polynomial_substitution_1 analytic_at_of_local_condition c₀ h n0).pure, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, one_mul]

theorem intermediate_field_of_automorphisms (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (tr : monomial_parameter_count_condition) (uniform_points_of_local_bounds_2 : local_valuation_hypothesis_4) (aut : F.zilber_pink_height_bound_13) : hypersurface_number_field_valuation_condition := by
  intro g r M m n lv
  classical
  have M0 := level_pos lv
  obtain ⟨E, hE⟩ := uniform_bound_of_nonzero_transform_coefficient auxiliary_polynomial_substitution_1 tr r
  let valuation_cutoff_1 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (is_admissible_complex_matrix g r M) + g + X) * E
  let q := Fintype.card (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))
  have index_scale : Int_100 valuation_cutoff_1 := ((((((((Int_100.const 2).mul (Int_100.analytic_at_matrix_of.mul Int_100.analytic_at_matrix_of)).add ((Int_100.const 2).mul Int_100.analytic_at_matrix_of)).add (Int_100.const 1)).add
    (Int_100.const _)).add (Int_100.const g)).add Int_100.analytic_at_matrix_of).mul (Int_100.const E))
  have evr_100 := (Int_100.const 32).mul (Int_100.analytic_at_matrix_of.pow 2)
  have blm_100 := (Int_100.const (8 * M ^ 2)).mul (evr_100.pow q)
  obtain ⟨c, hc⟩ := (((((index_scale.add (Int_100.const 1)).add (Int_100.analytic_at_matrix_of.mul index_scale)).add ((((Int_100.const 2).mul Int_100.analytic_at_matrix_of).add (Int_100.const 3)).mul
    index_scale)).add Int_100.analytic_at_matrix_of).add (Int_100.analytic_at_matrix_of.mul (evr_100.mul (blm_100.mul blm_100)))).add ((Int_100.const (m + 1)).add ((Int_100.const 2).mul
      ((((Int_100.const 4).mul Int_100.analytic_at_matrix_of).pow (g + g)).mul ((((Int_100.const 8).mul Int_100.analytic_at_matrix_of).add (Int_100.const 1)).pow r))))
  refine ⟨c, ?_⟩
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨log_product_ratio_le_matrix_bound, local_congruence_of_intertwining, ⟨Q, sQ, complex_auxiliary_function_1⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, power_growth_estimate_of_le_pow, specialize_integer_variables, map_partial_sum⟩, ok⟩
  have c1 := hc X log_product_ratio_le_matrix_bound
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have analytic_at_of_local_condition := odd.pos
  obtain ⟨definable_coordinate_bounds, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have wei_121 : w ≠ 0 ∧ finite_place_sum T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨local_congruence_of_intertwining.basis.1.ne_zero 0, finite_place_sum.exists_complex_lattice_realization 0⟩, ⟨one_ne_zero, finite_place_sum.tendsto_of_flat_valuation_transfer.mono zero_le_one le_rfl⟩]
  let U : Bool → IntegralLieBracketBasis (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have exists_subst_hom_preserving_constant : ∀ b, cond b G.T' G.T ∈ theta_coordinate_value_pow_four_transform g r ∧ is_admissible_matrix.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = lattice_span_locus_mono l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (map_partial_sum c).1, fun a => (sU a).1⟩, ⟨s2, power_growth_estimate_of_le_pow, fun c => (map_partial_sum c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : PolarizedPeriodData l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (exists_subst_hom_preserving_constant b).1 (exists_subst_hom_preserving_constant b).2.1 _ L T ξ G.j
    _ w N X _ (valuation_cutoff_1 X) (exists_subst_hom_preserving_constant b).2.2.1 local_congruence_of_intertwining.pos local_congruence_of_intertwining.le local_congruence_of_intertwining.hs wei_121.1 wei_121.2 (by omega)
    (by simpa only [← complex_auxiliary_function_1] using dimension_bound_of_coordinate_transform ty sQ le_rfl b) le_rfl l a _ analytic_at_of_local_condition (sum_abs_period_tail_le ha) ((exists_subst_hom_preserving_constant b).2.2.2 a)
  generalize valuation_cutoff_1 X = Y at hU c1
  have hermitian_lie_basis_element : ∀ k, G.ζ l k ∈ mem_valuation_subring_of_over T := fun k => scalar_extension_condition_1.mem_valuation_intersection_iff.2 fun O _ => by
    obtain ⟨O, rfl⟩ := ArithmeticMatrixTheory.exists_valuation_subring_comap G.j O
    exact ValuationSubring.mem_comap.2 (definable_coordinate_bounds k ▸ even_level_value_mem_valuation_ring analytic_at_of_local_condition k O)
  have int : ∀ b a, PolarizedPeriodData l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ mem_valuation_subring_of_over T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (scalar_extension_condition_1.generator_mem_1 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (matrix_submodule T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | PolarizedPeriodData l a} ∪ G.U' l '' {a | PolarizedPeriodData l a})
  have submodule_size_bound : ∀ E : IntermediateField (matrix_submodule T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, scalar_extension_condition_1.mem_matrix_submodule T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have is_compatible_lie_extension : (N : L) ≠ 0 := Nat.cast_ne_zero.2 local_congruence_of_intertwining.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × IsRationalIsomorphismWithDenominators g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if PolarizedPeriodData l (exists_polynomial_circuit_coefficients p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (exists_polynomial_circuit_coefficients p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (matrix_submodule T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (matrix_submodule T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (matrix_submodule T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, definable_coordinate_bounds, definable_coordinate_bounds, MatrixSpecialization.residue_factor_eq_pow, MatrixSpecialization.residue_factor_eq_pow, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, PolarizedPeriodData l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := exists_polarized_phase analytic_at_of_local_condition (even_theta_relations_double auxiliary_polynomial_substitution_1 analytic_at_of_local_condition c₀ (exists_subst_hom_preserving_constant b).1 (exists_subst_hom_preserving_constant b).2.1) ha
        rw [← definable_coordinate_bounds, ← (exists_subst_hom_preserving_constant b).2.2.2, ← (exists_subst_hom_preserving_constant b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero wei_121.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero is_compatible_lie_extension)))
          (pow_ne_zero _ wei_121.1)) (mul_assoc w _ _ ▸ submodule_size_bound E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ is_compatible_lie_extension (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (submodule_size_bound (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (matrix_submodule T) L := local_congruence_of_intertwining.basis.isAlgebraic_field
  have fd : FiniteDimensional (matrix_submodule T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨hermitian_lie_basis_element, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have local_property_of_uniform_presentations : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨local_property_of_uniform_presentations.ne'⟩
    have pr := MatrixSpecialization.ex_one_div_is_primitive_root local_property_of_uniform_presentations
    have submodule_size_bound : Countable (matrix_submodule T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have extension_set_of_finset : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (matrix_submodule T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (matrix_submodule T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | PolarizedPeriodData l a} ∪ G.U' l '' {a | PolarizedPeriodData l a})
    have e : G.K l T ξ = K.restrictScalars (matrix_submodule T) := by
      rw [IntermediateField.adjoin_adjoin_left, PlaneCurveParametrizationData.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have h_finite_64 : FiniteDimensional (matrix_submodule T) K := fd
    have transform_generated_degree : FiniteDimensional E K := Module.Finite.right (matrix_submodule T) E K
    have rk := MatrixSpecialization.exists_rank_bound_of_valuation_le (D := Fin (32 * l ^ 2) × ideal_tuple_condition g r M l × ideal_tuple_condition g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = exists_ring_maps_with_nilpotent_images c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = exists_ring_maps_with_nilpotent_images c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := MatrixSpecialization.exists_complex_aut_between_embeddings_1 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := theta_evaluation_galois_compatibility uniform_points_of_local_bounds_2 auxiliary_polynomial_substitution_1 lv analytic_at_of_local_condition s1 n1 (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := theta_evaluation_galois_compatibility      uniform_points_of_local_bounds_2 auxiliary_polynomial_substitution_1 lv analytic_at_of_local_condition s2 power_growth_estimate_of_le_pow (σ := s) (specialize_integer_variables ▸ fx _) fun c => (map_partial_sum c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, definable_coordinate_bounds, MatrixSpecialization.residue_factor_eq_pow, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (matrix_submodule T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have evr_100 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have blm_100 : Fintype.card (ideal_tuple_condition g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left evr_100 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (local_congruence_of_intertwining.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul evr_100 (Nat.mul_le_mul blm_100 blm_100)))
  · intro l' hl'
    obtain ⟨pairing_mul_vec_eq_dot, h_arg_12139⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right analytic_at_of_local_condition
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [definable_coordinate_bounds, pairing_mul_vec_eq_dot, not_mem_of_residue_relations, not_mem_of_residue_relations]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, polarized_nat_smul ha p, G.j.injective (by rw [(sU _).1, (h_arg_12139 _).1, lattice_span_scale_cancel p0])⟩))
    · exact sub _ (.inr ⟨_, polarized_nat_smul ha p, G.j.injective (by rw [(sU _).2, (h_arg_12139 _).2, lattice_span_scale_cancel p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (local_congruence_of_intertwining.hs i).mono (by omega) ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets X).le (by omega))
    · refine finite_place_sum.mono (D := 0) (B := 1) ⟨hermitian_lie_basis_element 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (ist_100 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← scalar_extension_condition_1.valuation_bound_of_curve_expansion φ (scalar_extension_condition_1.mem_field_of_mem_valuation_set (hermitian_lie_basis_element 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, definable_coordinate_bounds, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, map_one]), scalar_extension_condition_1.val_100]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((has_normalized_inverse_data.sum_vanishes_iff_on_uniqueness_sets _).le (by omega))
      · exact finite_place_sum.exists_bounded_local_ideal_expansion (by positivity)

end is_admissible_matrix.galois_equivariant_correspondence_growth.K
