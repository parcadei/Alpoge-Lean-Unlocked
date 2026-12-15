import P.NormKroneckerEqMul_M86950
import P.Jump_M78320
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.Z
open ArithmeticPolynomials_5 ArithmeticPolynomials_5.C Function
attribute [local irreducible] exists_ring_maps_with_nilpotent_images
variable {i c c' x y : ℕ} {f g : ℕ → ℕ}

theorem weighted_residue_bound (c : ℕ) (h : x ≤ y := by omega) (hc : c ≤ 999 := by omega) : T c x ≤ W y :=
  tower_le_refinement ((show c + x + 4 ≤ y + 65536 by omega).trans (term_le_fibre_bound 9 _))
theorem self_le_growth (x : ℕ) : x ≤ W x := (le_iterate 0 x).trans (weighted_residue_bound 0)
theorem mem_pow_of_le : Monotone W := fun _ _ h => refinement_mono_left (transform_mono le_rfl h) 1
theorem iterate_le_iterate {a b : ℕ} (h : a ≤ b) (h' : x ≤ y) : W^[a] x ≤ W^[b] y :=
  (mem_pow_of_le.iterate a h').trans (mem_pow_of_le.monotone_iterate_of_le_map (self_le_growth y) h)
theorem iterate_le_succ_level (m : Monotone g) (h : ∀ x, f x ≤ g^[c] x) (n x : ℕ) : f^[n] x ≤ g^[c * n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply', Nat.mul_succ, add_comm, iterate_add_apply]; exact (h _).trans (m.iterate c ih)
attribute [local irreducible] W T

theorem mat_110 {a b c d m w U : ℝ} (t0 : 0 ≤ a * (b * c)) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (wei_121 : 0 ≤ w) (c1 : 4 * (a * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ U) : a * (b * (c * ((d * (2 * U) + w) / m + 1))) ≤ U := by
  rw [← mul_assoc b, ← mul_assoc a, div_add_one (by linarith), ← mul_div_assoc, div_le_iff₀ (by linarith)]
  generalize a * (b * c) = t at t0 c1
  have u1 : w + m ≤ U := by linarith [mul_nonneg wei_121 (sub_nonneg.2 m1)]
  have t1 : 4 * t ≤ m := by linarith [mul_nonneg t0 (sub_nonneg.2 d1)]
  have threshold_subspace_1 : 0 ≤ U := by linarith
  linarith [mul_le_mul_of_nonneg_right c1 threshold_subspace_1, mul_le_mul t1 u1 (by linarith) (by linarith), mul_nonneg threshold_subspace_1 (show 0 ≤ m by linarith)]
theorem exists_exceptional_integer_for_valuations : number_field_valuation_hypothesis_15 := fun isi_100 homogeneous_relations_change_basis exists_uniform_lattice_bound_1 exists_generators_and_derivations projection_eq_of_bracket_eq_zero cr en M κ δ D k ok => by
  obtain ⟨k₁, h₁⟩ : ∃ x, x = T 60 k := ⟨_, rfl⟩
  obtain ⟨J, blo_104⟩ : ∃ x, x = W^[3 * T 42 k₁] k₁ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a1 : k ≤ k₁ := h₁ ▸ le_iterate _ _
  have a2 : k₁ ≤ J := blo_104 ▸ iterate_le_iterate (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := hu ▸ iterate_le_iterate (a := 0) (b := 4) (by omega) le_rfl
  have le_one_sub_inv_mul := self_le_growth u
  obtain ⟨M', D₁, o₁, x₁⟩ := isi_100 M κ δ D k _ ok (W u) (((iterated_bound_of_le 62 (flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations (x := W u) 0)).add (Le.measure_singleton_eq_zero (le_iterate 0 _)))
    le_rfl)).trans (weighted_residue_bound 62 le_rfl)).trans (by
      rw [hu, blo_104]
      refine (iterate_add_apply W 6 _ _).ge.trans ((iterate_le_iterate le_rfl (h₁.trans_le (weighted_residue_bound 60 le_rfl))).trans ((iterate_succ_apply W _ k).ge.trans
        (iterate_le_iterate (flat_local_transfer_1 3 103 ((Le.add Le.exists_exponential_counting_parameters (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero (iterated_bound_of_le 103 h₁.le)))).add (Le.bounded_projection_nat_cast (a := 1) (by omega)))) le_rfl)))))
  rw [← h₁] at o₁
  have u1 : (1 : ℝ) ≤ u := Nat.one_le_cast.2 (le_trans (le_trans (by norm_num) (contains_special_linear_growth 60 k)) (by omega))
  have key : ∀ (n : ℕ) (D : OrthogonalMatrixSplitting M' κ δ), D.AffineRelationSystem k₁ (W u) → D.InvolutionPreservingRepresentation → ¬ D.wit_100 1 (2 ^ n * u) := fun n => by
    induction n with
    | zero =>
      intro D o _
      rw [pow_zero, one_mul]
      exact (exists_uniform_lattice_bound_1 _ _ _ D _ _ o).2 u ((iterated_bound_of_le 8 (flat_local_transfer_1 1 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations (x := u) 0)).add (Le.measure_singleton_eq_zero (le_iterate 0 _))) le_rfl)).trans (weighted_residue_bound 8 le_rfl))
    | succ n ih =>
      intro D o homogeneous_relation_matrix lo
      have n1 : u ≤ 2 ^ n * (u : ℝ) := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
      rw [pow_succ', mul_assoc] at lo
      generalize 2 ^ n * (u : ℝ) = U at ih lo n1
      have threshold_subspace_1 : 0 ≤ U := by linarith
      obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, ⟨scaled_det_eq_of_mem_span⟩⟩ := exists_generators_and_derivations _ _ _ D _ _ o (weighted_residue_bound 40) _ (fun x => W (W (T 95 x))) (by linarith) lo
        (fun _ _ h => mem_pow_of_le (mem_pow_of_le (transform_mono le_rfl h))) fun x => (transform_mono (by omega) le_rfl).trans ((self_le_growth _).trans (self_le_growth _))
      replace deriv_eq_sub_base_value := (deriv_eq_sub_base_value.trans (iterate_le_succ_level (c := 3) mem_pow_of_le (fun x => mem_pow_of_le (mem_pow_of_le (weighted_residue_bound 95 le_rfl))) _ _)).trans blo_104.ge
      have evr_100 : W (W (W (T 95 j))) ≤ u := hu ▸ mem_pow_of_le (mem_pow_of_le (mem_pow_of_le (weighted_residue_bound 95 deriv_eq_sub_base_value)))
      have blm_100 := (self_le_growth _).trans (self_le_growth (W (T 95 j)))
      have def_100 := self_le_growth (W (W (T 95 j)))
      have par_102 : T 50 j ≤ T 95 j := transform_mono (by omega) le_rfl
      have auxiliary_height_bound := le_iterate 40 k₁
      have polynomial_matrix_data_1 := le_iterate 50 j
      have ideal_polynomial_data : 65536 ≤ T 95 j := contains_special_linear_growth _ _
      obtain ⟨exists_integral_regular_representation⟩ := projection_eq_of_bracket_eq_zero _ _ _ D _ _ o _ j _ _ _ auxiliary_height_bound derivation_coordinate_eq_sum par_102 le_rfl (by omega) (by linarith) lo scaled_det_eq_of_mem_span
      have c1 : 4 * (T 4 k₁ * (T 40 (T 50 j) * T 20 (T 50 j)) * T 4 (T 40 k₁)) ≤ T 95 j := flat_local_transfer_1 4 91 (Le.mul Le.exists_exponential_counting_parameters
        (((Le.measure_singleton_eq_zero (transform_mono (by omega) (by omega))).mul ((Le.measure_singleton_eq_zero (iterated_bound_of_le 91 le_rfl)).mul (Le.measure_singleton_eq_zero (iterated_bound_of_le 91 le_rfl)))).mul
          (Le.measure_singleton_eq_zero (transform_mono (by omega) derivation_coordinate_eq_sum))))
      have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ u :=
        ((flat_local_transfer_1 2 0 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 blm_100)).mul ((Le.measure_singleton_eq_zero (le_iterate 0 _)).add Le.exists_exponential_counting_parameters)) le_rfl).trans (weighted_residue_bound _ le_rfl)).trans evr_100
      have curve_point_vanishing_of_fiber_hypotheses := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((iterated_bound_of_le 33 (flat_local_transfer_1 2 0 (((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations (x := u) 0)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))).add
        (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 evr_100))) le_rfl)).trans (weighted_residue_bound 33 le_rfl)) (by positivity) exists_integral_regular_representation
      have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (contains_special_linear_growth a x))
      have p1 := p 4 k₁
      have p2 := p 40 (T 50 j)
      have projection_eq_of_bracket_eq_zero := p 20 (T 50 j)
      have transpose_mul_form_eq_form_mul := p 4 (T 40 k₁)
      have closed_pair_orbit_bound := p 95 j
      replace en := fun ε => en _ _ _ D _ _ o (T 50 j) ε (by omega)
      replace homogeneous_relations_change_basis := fun g U => homogeneous_relations_change_basis _ _ _ D _ _ o g U homogeneous_relation_matrix (by omega)
      replace c1 := (Nat.cast_le (α := ℝ)).2 c1
      replace c2 := ((Nat.cast_le (α := ℝ)).2 c2).trans n1
      have mul_vec_mem := (W (W (T 95 j))).cast_nonneg (α := ℝ)
      push_cast at c1 c2
      generalize ((T 4 k₁ : ℕ) : ℝ) = a, ((T 40 (T 50 j) : ℕ) : ℝ) = b, ((T 20 (T 50 j) : ℕ) : ℝ) = c, ((T 4 (T 40 k₁) : ℕ) : ℝ) = d,
        ((W (W (T 95 j)) : ℕ) : ℝ) = w, ((T 95 j : ℕ) : ℝ) = m at c1 c2 curve_point_vanishing_of_fiber_hypotheses p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound mul_vec_mem en homogeneous_relations_change_basis
      have e1 : 1 ≤ c * ((d * (2 * U) + w) / m + 1) := one_le_mul_of_one_le_of_one_le projection_eq_of_bracket_eq_zero (le_add_of_nonneg_left (by positivity))
      obtain ⟨g, g1, g2⟩ := en _ e1 homogeneous_relation_matrix curve_point_vanishing_of_fiber_hypotheses
      obtain ⟨D', o', h_loc_10280, lo'⟩ := homogeneous_relations_change_basis g _ g1 (one_le_mul_of_one_le_of_one_le p2 e1) g2
      exact ih D' o' h_loc_10280 fun z hz => (lo' z hz).trans (mat_110 (by positivity) transpose_mul_form_eq_form_mul closed_pair_orbit_bound mul_vec_mem c1 c2)
  obtain ⟨U, hU⟩ := (exists_uniform_lattice_bound_1 _ _ _ D₁ _ _ o₁).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt U one_lt_two
  exact key n D₁ o₁ x₁ fun z hz => (hU z hz).trans (hn.le.trans (le_mul_of_one_le_right (by positivity) u1))

end ValuedPolynomialAlgebra.Z
