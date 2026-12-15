import P.CompatibleLevelOperators_M44201

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.PolynomialFunctionFields
open MvPolynomial hiding funext
open SiegelGeometry.F PolynomialExtension CompatibleLevelOperators
open weierstrass_series_ideal (fg_adjoin_and_is_transcendence_basis homogeneous_relation_bound_2 ev independent_restrictions_le_height_bound)

variable {G A ι : Type} [Group G] [MulAction G A] [Fintype ι] {T : CompatibleLevelOperators G A} {z : A → ι → ℂ} {a b N r k w n e c : ℕ} {g : G}
  {W W' B Y : Set A}
theorem projective_condition_of_span {τ : Type} {s s' : A → τ → ℂ} (h : complex_coordinate_family_condition_on W s) (l : ∀ y ∈ W, ∃ y' ∈ W', ∃ c : ℂ, s y = c • s' y') : complex_coordinate_family_condition_on W' s' :=
  fun j P p q => h j P p fun y m => by
    obtain ⟨y', m', c, e⟩ := l y m
    rw [e]; exact (differential_independence_3.scaled_from_cols_weight_le p c _).trans (mul_eq_zero_of_right _ (q y' m'))
def FinitelyGeneratedRelAlgClosedBase (z : A → ι → ℂ) (W : Set A) (n : ℕ) : Prop := ∃ I : Fin n → ι, complex_coordinate_family_condition_on W fun y => z y ∘ I
theorem FinitelyGeneratedRelAlgClosedBase.mono (h : FinitelyGeneratedRelAlgClosedBase z W n) (l : W ⊆ W') : FinitelyGeneratedRelAlgClosedBase z W' n := h.imp fun _ p => projective_condition_of_span p fun y m => ⟨y, l m, 1, (one_smul _ _).symm⟩
theorem aeval_preserves_congruence (l : g ∈ T.BranchedFiberData r) (e : a + 2 * r ≤ b) (h : ∀ x ∈ B, g • x ∈ permuted_coordinate_valuation_gap (T.Γ a) Y) : ∀ x ∈ permuted_coordinate_valuation_gap (T.Γ b) B, g • x ∈ permuted_coordinate_valuation_gap (T.Γ a) Y := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  simpa [mul_smul] using smul_mem_valuation_gap (T.exists_alg_equiv_of_fixed_values r a b e g l γ p) (h x m)
theorem exists_local_action_control (s : T.SubspaceDivisorData a W) (l : B ⊆ W) (norm_sq_mul_pow_le_sum_of_squares : ∀ α : G, (∀ x ∈ B, α • x ∈ W) → α ∈ T.BranchedFiberData r) : ∃ H : Subgroup G,
    (∀ α : G, (∀ x ∈ B, α • x ∈ permuted_coordinate_valuation_gap (T.Γ (a + 2 * r)) B) → α ∈ H) ∧ ∀ h ∈ H, ∀ x ∈ B, h • x ∈ W := by
  have c1 : ∀ h ∈ Submonoid.closure {α : G | ∀ x ∈ B, α • x ∈ permuted_coordinate_valuation_gap (T.Γ (a + 2 * r)) B}, ∀ α : G, (∀ x ∈ B, α • x ∈ W) →
      ∀ x ∈ B, (α * h) • x ∈ W := fun h m => by
    induction m using Submonoid.closure_induction with
    | mem h m => exact fun α p x q => mul_smul α h x ▸ valuation_image_subset_of_divisor s (aeval_preserves_congruence (norm_sq_mul_pow_le_sum_of_squares α p) le_rfl (fun x q => subset_coordinate_closure (p x q)) _ (m x q))
    | one => simp only [mul_one]; exact fun _ p => p
    | mul u v _ _ p q => exact fun α t => mul_assoc α u v ▸ q _ (p α t)
  have c2 := fun (h : G) m => one_mul h ▸ c1 h m 1 fun x q => (one_smul G x).symm ▸ l q
  refine ⟨⟨Submonoid.closure _, fun {δ} m => ?_⟩, fun α p => Submonoid.subset_closure p, c2⟩
  obtain ⟨S, hS⟩ := T.fin r (a + 2 * r)
  choose t t1 t2 using fun n : ℕ => hS _ (norm_sq_mul_pow_le_sum_of_squares _ (c2 _ (pow_mem m n)))
  obtain ⟨i, j, lt, q⟩ := S.finite_toSet.exists_lt_map_eq_of_forall_mem t1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem (t2 i) (inv_mem (t2 (i + j + 1)))
  rw [show δ⁻¹ = δ ^ j * (δ ^ i * (t i)⁻¹ * (δ ^ (i + j + 1) * (t (i + j + 1))⁻¹)⁻¹) by rw [← q]; group]
  exact mul_mem (pow_mem m j) (Submonoid.subset_closure fun x p => ⟨_, this, x, p, rfl⟩)
theorem compare_local_measure_profiles {H : Subgroup G} (wei_121 : 0 < w) (norm_bound_operator_action : a ≤ b) (bN : b ≤ N) (s : T.valuation_tuple_equivalent N B) (l : T.Γ b ≤ H)
    (h : ∀ δ ∈ T.Γ a, (∀ x ∈ B, δ • x ∈ permuted_coordinate_valuation_gap (T.Γ b) B) → δ ∈ H) : ∃ C, ∀ K m, log_height_le_finrank_mul (T.F a (K + w * C)) B m →
      log_height_le_finrank_mul (T.F b K) (permuted_coordinate_valuation_gap (T.Γ a ⊓ H) B) ((T.Γ b).relIndex (T.Γ a ⊓ H) * m) := by
  classical
  obtain ⟨σ, r1, r2, add_le_mul_add_div⟩ := exists_theta_addition_numerator (T.real_imag_entry_realizations (T.mem_branched_fiber a) b)
  have valuation_det_le_of_span := (exists_group_translate_subset bN s.1).1
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := Set.not_subset.1 fun u => by
    obtain ⟨_, ⟨p, rfl⟩, v⟩ := (T.bounded_doubled_coordinates (Set.finite_range fun p : {q // σ q ∈ H} × {q // σ q ∉ H} =>
      {x | ((σ p.2)⁻¹ * σ p.1) • x ∈ permuted_coordinate_valuation_gap (T.Γ b) B}) (by
        rintro _ ⟨p, rfl⟩; exact closed_preimage_mul_vec (T.mem_branched_fiber a _ (mul_mem (inv_mem (r1 _)) (r1 _))) bN valuation_det_le_of_span)).2 B s u
    exact p.2.2 (by simpa using mul_mem p.1.2 (inv_mem (h _ (mul_mem (inv_mem (r1 _)) (r1 _)) v)))
  obtain ⟨C, χ, x⟩ := det_linear_evaluations_eq_det_mul_det (T.bounded_doubled_coordinates (Set.finite_range fun q : {q // σ q ∉ H} => {x | (σ q)⁻¹ • x ∈ permuted_coordinate_valuation_gap (T.Γ b) B}) (by
      rintro _ ⟨p, rfl⟩; exact closed_preimage_mul_vec (T.mem_branched_fiber a _ (inv_mem (r1 _))) le_rfl valuation_det_le_of_span)).1 (fun q : {q // σ q ∈ H} => σ q • y)
    (fun q => ⟨T.mem _ _ (closed_subset_1 s.1 mixed_anticommutator_eq_scaled_delta), by rintro ⟨_, ⟨p, rfl⟩, u⟩; exact y2 ⟨_, ⟨(q, p), rfl⟩, by simpa [mul_smul] using u⟩⟩)
    (orbit_representative_relation (β := 1) (by simpa using fun q _ => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z)
      (fun q q' u => Subtype.ext (add_le_mul_add_div _ _ u)) (closed_subset_1 s.1 mixed_anticommutator_eq_scaled_delta)) w wei_121
  refine ⟨C, fun K m u => family_le_mono (m := Fintype.card {q // σ q ∈ H} * m) (fun f hf => ?_) (Nat.mul_le_mul_right _ (card_le_rel_index_of_coset_injective
    (T.real_imag_entry_realizations (H := T.Γ a ⊓ H) (fun g p => T.mem_branched_fiber a g p.1) b) (fun q : {q // σ q ∈ H} => σ q) (fun q => ⟨r1 _, q.2⟩) fun q q' u => Subtype.ext (add_le_mul_add_div _ _ u))) subset_rfl⟩
  obtain ⟨c, c0, v⟩ := differential_independence_3.exists_nontrivial_simultaneous_relation u _ (fun i t => trace r1 r2 add_le_mul_add_div ((T.dyadic_quadratic_valuation_bound b).transfer_invariant_valuation_predicate.mul _ _ _ (hf t) _ (x i).1)) (by simp)
  have pair_eq_code_of_equality := exists_simultaneous_valuation_witness (T.dyadic_quadratic_valuation_bound b).transfer_invariant_valuation_predicate hf c
  have := det_eq_vandermonde_sum (T.dyadic_quadratic_valuation_bound N).transfer_invariant_valuation_predicate (field_condition_of_nonempty_compatible (T.dyadic_quadratic_valuation_bound N) s) (fun i j : {q // σ q ∈ H} => evaluation_mem_span_generators (T.mem_branched_fiber a _ (r1 j)) bN (x i).1)
    (fun j => evaluation_mem_span_generators (T.mem_branched_fiber a _ (r1 j)) bN pair_eq_code_of_equality) mixed_anticommutator_eq_scaled_delta (fun i j => (specialization_ne_of_nonzero (closed_subset_1 s.1 mixed_anticommutator_eq_scaled_delta)).trans ((x i).2.2 j)) fun y m i => by
      rw [← v i y m]
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Fintype.sum_subtype_add_sum_subtype fun q => σ q ∈ H, Finset.sum_eq_zero (s := (Finset.univ : Finset {q // σ q ∉ H}))
        fun q _ => by simp [height_estimate_of_quartic_duplication, (x i).2.1 (σ q • y) ⟨_, ⟨q, rfl⟩, subset_coordinate_closure (by simpa using m)⟩], add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [height_estimate_of_quartic_duplication, Pi.mul_apply, pow_add, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨c, c0, ?_⟩
  rintro _ ⟨g, p, y, m, rfl⟩
  obtain ⟨q, t⟩ := r2 g p.1
  simpa [mul_smul] using (pair_eq_code_of_equality.2 _ t _ (T.mem (σ q) y (closed_subset_1 s.1 m))).trans (mul_eq_zero_of_right _
    ((specialization_ne_of_nonzero (closed_subset_1 s.1 m)).1 (this ⟨q, by simpa using H.mul_mem (inv_mem (l t)) p.2⟩ y m)))

structure PositiveWeightFrame (T : CompatibleLevelOperators G A) (z : A → ι → ℂ) (w : ℕ) : Prop where
  wei_121 : 0 < w
  exists_valuation_comparison_family : ∀ i, (z · i) ∈ T.F 0 w
  ne : ∀ y ∈ T.Ω, ∃ i, z y i ≠ 0
  int : ∀ a k, ∀ f ∈ T.F a (w * k), polynomial_representation_on_set T.Ω k f z
  graded_integrality_of_independent_coordinates : polynomial_dimension_principle
  shifted_commutator_sandwich_eq_zero : coordinate_field
  mul_106 : projective_image_homogenization_principle
variable (Z : PositiveWeightFrame T z w)
include Z
theorem le_dimension_iff_regular_field (s : T.valuation_tuple_equivalent a W) : n ≤ T.mollify_support_and_fderiv a W ↔ FinitelyGeneratedRelAlgClosedBase z W (n + 1) := by
  have M := T.dyadic_quadratic_valuation_bound a
  refine (le_dim_iff_exists_family Z.shifted_commutator_sandwich_eq_zero Z.mul_106 T.exists_bounded_integer_kernel_generators M.dyadic_quadratic_valuation_bound.1 s n).trans ⟨fun ⟨I, p⟩ => Z.graded_integrality_of_independent_coordinates _ _ _ _ _ _ _ _ _ M.transfer_invariant_valuation_predicate (field_condition_of_nonempty_compatible M s) M.dyadic_quadratic_valuation_bound.2.1 Z.wei_121 (fun _ => M.dyadic_quadratic_valuation_bound.2.2 _)
    (fun i => mem_filtration_of_le_1 a.zero_le (Z.exists_valuation_comparison_family i)) p fun f q => (Z.int _ _ f q).imp fun P u => ⟨u.1, u.2.1, fun y m => u.2.2 y (closed_subset_1 s.1 m)⟩,
    fun ⟨I, p⟩ => Z.graded_integrality_of_independent_coordinates _ _ _ _ _ _ _ _ _ M.transfer_invariant_valuation_predicate (field_condition_of_nonempty_compatible M s) Z.wei_121 M.dyadic_quadratic_valuation_bound.2.1 (fun _ => mem_filtration_of_le_1 a.zero_le (Z.exists_valuation_comparison_family _)) M.dyadic_quadratic_valuation_bound.2.2 p fun f q => ?_⟩
  obtain ⟨P, u, v⟩ := M.full _ f q
  refine ⟨_, Polynomial.monic_X_sub_C P, fun m => ?_, fun y m => by simp [v y (closed_subset_1 s.1 m)]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  · simpa using u.neg
  · simpa using isHomogeneous_one _ _
  · simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _
theorem regular_function_field_of_orbit (l : B ⊆ T.Ω) (h : FinitelyGeneratedRelAlgClosedBase z (permuted_coordinate_valuation_gap (T.Γ a) B) n) : FinitelyGeneratedRelAlgClosedBase z B n := h.imp fun I p => projective_condition_of_span p (by
  rintro _ ⟨γ, q, x, m, rfl⟩
  exact ⟨x, m, _, funext fun i => (Z.exists_valuation_comparison_family _).2 γ (T.anti a.zero_le q) x (l m)⟩)
theorem regular_function_pullback (s : T.valuation_tuple_equivalent N B) (l : g ∈ T.BranchedFiberData r) (e : 2 * r ≤ N) (h : FinitelyGeneratedRelAlgClosedBase z B n) : FinitelyGeneratedRelAlgClosedBase (fun y i => T.height_estimate_of_quartic_duplication g w (z · i) y) B n := by
  obtain ⟨I, p⟩ := h
  refine Z.graded_integrality_of_independent_coordinates _ _ _ _ _ _ _ _ _ (T.dyadic_quadratic_valuation_bound N).transfer_invariant_valuation_predicate (field_condition_of_nonempty_compatible (T.dyadic_quadratic_valuation_bound N) s) Z.wei_121 Z.wei_121 (fun _ => mem_filtration_of_le_1 N.zero_le (Z.exists_valuation_comparison_family _))
    (fun i => evaluation_mem_span_generators l (by omega) (Z.exists_valuation_comparison_family i)) p fun f q => (Z.int _ _ _ (evaluation_mem_span_generators (T.inv _ _ l) le_rfl q)).imp fun P u =>
      ⟨u.1, u.2.1, fun y m => ?_⟩
  have o := closed_subset_1 s.1 m
  have eventually_eq_of_equal_invariants := pow_ne_zero w (T.automorphy_factor_action g g y o).1
  have derivation_coordinate_eq_sum : T.J 1 y = 1 := by simpa [(T.automorphy_factor_action 1 1 y o).1] using (T.automorphy_factor_action 1 1 y o).2
  have v := u.2.2 _ (T.mem g y o)
  rw [slash_action_transform o, inv_mul_cancel, pow_mul, show z (g • y) = T.J g y ^ w • fun i => T.height_estimate_of_quartic_duplication g w (z · i) y from
    funext fun i => (mul_div_cancel₀ _ eventually_eq_of_equal_invariants).symm, show T.height_estimate_of_quartic_duplication 1 (w * w) f y = f y by simp [height_estimate_of_quartic_duplication, derivation_coordinate_eq_sum]] at v
  exact (mul_eq_zero.1 ((differential_independence_3.sc₂ u.2.1 _ _ _).symm.trans v)).resolve_left (pow_ne_zero _ eventually_eq_of_equal_invariants)
theorem eventually_plane_integral_estimate {H : Subgroup G} {β : G} {r' : ℕ} (s : T.valuation_tuple_equivalent N B) (l : ∀ h ∈ H, h ∈ T.BranchedFiberData r ∧ β * h * β⁻¹ ∈ T.Γ 0 ∧ ∀ x ∈ B, h • x ∈ Y)
    (l' : β ∈ T.BranchedFiberData r') (e1 : 2 * r' ≤ b) (e2 : b + 2 * r ≤ N) (rk : FinitelyGeneratedRelAlgClosedBase z B (e + 1)) :
    ∃ C, ∀ k, has_independent_restrictions (T.F b (w * k + w * C)) Y ((T.Γ b).relIndex H * (k + e).choose e) := by
  obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := exists_theta_addition_numerator (T.real_imag_entry_realizations (fun h m => (l h m).1) b)
  obtain ⟨I, p⟩ := regular_function_pullback Z s l' (by omega) rk
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta⟩ := s.2.1
  obtain ⟨C, χ, x⟩ := det_linear_evaluations_eq_det_mul_det (T.exists_bounded_integer_kernel_generators _ _ _ _ _ (T.dyadic_quadratic_valuation_bound b).dyadic_quadratic_valuation_bound.1).1.empty (fun q => ρ q • y) (fun q => ⟨T.mem _ _ (closed_subset_1 s.1 mixed_anticommutator_eq_scaled_delta), id⟩)
    (orbit_representative_relation (fun q => (l _ (r1 q)).2.1) (T.exists_alg_equiv_of_fixed_values r' 0 b (by omega) β l') add_le_mul_add_div (closed_subset_1 s.1 mixed_anticommutator_eq_scaled_delta)) w Z.wei_121
  have cont_diff_at_smul_fderiv_apply := fun i => evaluation_mem_span_generators (b := b) l' (by omega) (Z.exists_valuation_comparison_family (I i))
  refine ⟨C, fun k => homogeneous_relation_bound_2 (T.dyadic_quadratic_valuation_bound b).transfer_invariant_valuation_predicate cont_diff_at_smul_fderiv_apply (fun i => (x i).1) fun P h v => funext fun q => p k _ (h q) fun y m => (ev _ _ y).symm.trans
    (det_eq_vandermonde_sum (T.dyadic_quadratic_valuation_bound N).transfer_invariant_valuation_predicate (field_condition_of_nonempty_compatible (T.dyadic_quadratic_valuation_bound N) s) (fun j i => evaluation_mem_span_generators (l _ (r1 j)).1 e2 (x i).1) (fun i => mem_filtration_of_le_1 (by omega) (weierstrass_series_ideal.pow_mul_mem_of_span_mul_le (T.dyadic_quadratic_valuation_bound b).transfer_invariant_valuation_predicate cont_diff_at_smul_fderiv_apply (h i)))
      mixed_anticommutator_eq_scaled_delta (fun j i => ((specialization_ne_of_nonzero (closed_subset_1 s.1 mixed_anticommutator_eq_scaled_delta)).trans ((x i).2.2 j)).trans ne_comm) (fun y m j => ?_) q y m)⟩
  have o := closed_subset_1 s.1 m
  have eventually_eq_of_equal_invariants := (T.automorphy_factor_action β (ρ j) y o).1
  have u := v _ ((l _ (r1 j)).2.2 y m)
  rw [Finset.sum_apply] at u
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ (T.J (ρ j) y ^ (w * C) * (T.J (ρ j) y ^ w) ^ k)).trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) u))).resolve_left (by simp [eventually_eq_of_equal_invariants])
  rw [Pi.mul_apply, ev, ev, show (fun i => T.height_estimate_of_quartic_duplication β w (z · (I i)) (ρ j • y)) = T.J (ρ j) y ^ w • fun i => T.height_estimate_of_quartic_duplication β w (z · (I i)) y from
    funext fun i => transform_mul_left_invariant (Z.exists_valuation_comparison_family _) (l _ (r1 j)).2.1 o]
  refine Eq.trans ?_ (congrArg (· * _) (differential_independence_3.scaled_from_cols_weight_le (h i) _ _)).symm
  rw [height_estimate_of_quartic_duplication, mul_mul_mul_comm, mul_div_cancel₀ _ (pow_ne_zero _ eventually_eq_of_equal_invariants), mul_comm]; rfl
def has_normalized_inverse_data (T : CompatibleLevelOperators G A) (a : ℕ) (W : Set A) : Prop := ∃ r, ∀ (α : G) N B, a ≤ N → T.valuation_tuple_equivalent N B → B ⊆ W → W ⊆ permuted_coordinate_valuation_gap (T.Γ a) B →
  (∀ x ∈ B, α • x ∈ W) → α ∈ T.BranchedFiberData r
variable (fx : ∀ H : Subgroup G, (∃ r, ∀ h ∈ H, h ∈ T.BranchedFiberData r) → ∃ β, ∀ h ∈ H, β * h * β⁻¹ ∈ T.BranchedFiberData c) {S : Finset G}
  (hS : ∀ g ∈ T.BranchedFiberData c, ∃ t ∈ S, g * t⁻¹ ∈ T.Γ 0)
include fx hS
theorem exists_common_coordinate_indexing (s : T.valuation_tuple_equivalent a W) (s0 : T.valuation_tuple_equivalent N B) (theta_conjugation_inverse_matrix : a ≤ N) (l : B ⊆ W) (l' : W ⊆ permuted_coordinate_valuation_gap (T.Γ a) B) (norm_sq_mul_pow_le_sum_of_squares : has_normalized_inverse_data T a W) {τ : Type} [Fintype τ]
    (α : τ → G) (hα : ∀ i, ∀ x ∈ B, α i • x ∈ W) (inj : ∀ i j, α i * (α j)⁻¹ ∈ T.Γ a → i = j) (rk : FinitelyGeneratedRelAlgClosedBase z W (e + 1)) :
    ∃ d C, Fintype.card τ ≤ 2 * S.card * d ∧ ∀ k, has_independent_restrictions (T.F a (w * (k + C))) W (d * (k + e).choose e) := by
  classical
  have S0 : 0 < S.card := let ⟨β, h⟩ := fx ⊥ ⟨0, fun h m => T.mem_branched_fiber 0 h (bot_le (a := T.Γ 0) m)⟩
    let ⟨t, m, _⟩ := hS _ (h 1 (one_mem _)); Finset.card_pos.2 ⟨t, m⟩
  rcases lt_or_ge (Fintype.card τ) S.card with lt | ge
  · obtain ⟨I, p⟩ := rk
    exact ⟨1, 0, by omega, fun k => homogeneous_relation_bound_2 (T.dyadic_quadratic_valuation_bound a).transfer_invariant_valuation_predicate (fun i => mem_filtration_of_le_1 a.zero_le (Z.exists_valuation_comparison_family (I i))) (g := fun _ _ => 1) (fun _ => (T.dyadic_quadratic_valuation_bound a).transfer_invariant_valuation_predicate.algebraic_relation_of_cofinite_specializations 1)
      fun P h v => funext fun q => p k _ (h q) fun y m => by simpa [ev, Subsingleton.elim q 0, Function.comp_def] using v y m⟩
  obtain ⟨r, norm_sq_mul_pow_le_sum_of_squares⟩ := norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨B₁, s1, p1, bracket_quadratic_form_le⟩ := tow (b := N + 4 * r) s0 (by omega) (exists_stable_lattice_span (by omega) s0.1) subset_coordinate_closure
  have tez_100 : W ⊆ permuted_coordinate_valuation_gap (T.Γ a) B₁ := l'.trans (coordinate_closure_mono le_rfl (bracket_quadratic_form_le.trans (coordinate_closure_mono (T.anti theta_conjugation_inverse_matrix) subset_coordinate_closure)))
  have NondegenerateAdjointRepresentation := fun α => norm_sq_mul_pow_le_sum_of_squares α _ _ (by omega) s1 (p1.trans l) tez_100
  obtain ⟨H, h1, h2⟩ := exists_local_action_control s.1 (p1.trans l) NondegenerateAdjointRepresentation
  obtain ⟨β, hβ⟩ := fx H ⟨r, fun h m => NondegenerateAdjointRepresentation h (h2 h m)⟩
  obtain ⟨r', l'⟩ := T.all β
  obtain ⟨J, blo_104⟩ : ∃ J, J = N + 4 * r + 2 * r' := ⟨_, rfl⟩
  obtain ⟨B₂, s2, p2, definable_formula_exists_arrays⟩ := tow (b := J + 2 * r) s1 (by omega) (exists_stable_lattice_span (by omega) s1.1) subset_coordinate_closure
  have twm_100 : W ⊆ permuted_coordinate_valuation_gap (T.Γ a) B₂ := tez_100.trans (coordinate_closure_mono le_rfl (definable_formula_exists_arrays.trans (coordinate_closure_mono (T.anti (by omega)) subset_coordinate_closure)))
  have toH : ∀ r₀ ≤ r, ∀ δ ∈ T.BranchedFiberData r₀, (∀ x ∈ B₂, δ • x ∈ permuted_coordinate_valuation_gap (T.Γ J) B₂) → δ ∈ H := fun r₀ e δ p q => h1 δ fun x m =>
    aeval_preserves_congruence p (by omega) (fun x m => coordinate_closure_mono (T.anti (by omega)) (p2.trans subset_coordinate_closure) (q x m)) x (definable_formula_exists_arrays m)
  have h_le_3093 : T.Γ J ≤ H := fun γ p => toH 0 r.zero_le γ (T.mem_branched_fiber _ _ p) fun x m => ⟨γ, p, x, m, rfl⟩
  have MatrixParameterBounds : T.Γ J ≤ T.Γ a ⊓ H := le_inf (T.anti (by omega)) h_le_3093
  have ref : ∀ α : G, (∀ x ∈ B₁, α • x ∈ W) → ∃ γ ∈ T.Γ a, γ * α ∈ H ∧ ∀ x ∈ B₂, (γ * α) • x ∈ permuted_coordinate_valuation_gap (T.Γ J) B₂ := fun α p =>
    let ⟨γ, u, v⟩ := (exists_group_translate_subset (a := a) (by omega) (exists_group_translate_subset (by omega) s2.1).1).2 _ r α _ s2 (NondegenerateAdjointRepresentation α p) le_rfl fun x m =>
      coordinate_closure_mono le_rfl (subset_coordinate_closure.trans subset_coordinate_closure) (twm_100 (p x (p2 m)))
    ⟨γ, u, toH _ (zero_add r).le _ (T.mul _ _ _ (T.mem_branched_fiber _ _ u) _ (NondegenerateAdjointRepresentation α p)) v, v⟩
  obtain ⟨C₁, lo⟩ := eventually_plane_integral_estimate Z (H := (T.Γ 0).comap (MulAut.conj β).toMonoidHom ⊓ H) (Y := permuted_coordinate_valuation_gap (T.Γ a ⊓ H) B₂) s2 (fun h m =>
    ⟨NondegenerateAdjointRepresentation h (h2 h m.2), m.1, fun x q => by
      obtain ⟨γ, u, v, t⟩ := ref h (h2 h m.2)
      simpa [mul_smul] using smul_mem_valuation_gap (H := T.Γ a ⊓ H) (inv_mem ⟨u, (H.mul_mem_cancel_right m.2).1 v⟩) (coordinate_closure_mono MatrixParameterBounds subset_coordinate_closure (t x q))⟩)
    l' (by omega) le_rfl (regular_function_field_of_orbit Z (closed_subset_1 s2.1) (rk.mono twm_100))
  obtain ⟨C₂, up⟩ := compare_local_measure_profiles (a := a) Z.wei_121 (by omega) (by omega) s2 h_le_3093 fun δ p => toH 0 r.zero_le δ (T.mem_branched_fiber _ _ p)
  have i0 := T.real_imag_entry_realizations (fun h m => NondegenerateAdjointRepresentation h (h2 h m)) J
  have ist_101 := Subgroup.relIndex_mul_relIndex _ _ H MatrixParameterBounds inf_le_right
  have ite_101 := Subgroup.relIndex_mul_relIndex _ _ H (le_inf (show _ ≤ (T.Γ 0).comap (MulAut.conj β).toMonoidHom from
    T.exists_alg_equiv_of_fixed_values r' 0 J (by omega) β l') h_le_3093) inf_le_right
  choose γ g1 g2 _ using fun i => ref (α i) fun x m => hα i x (p1 m)
  have ite_102 := card_le_rel_index_of_coset_injective (right_ne_zero_of_mul (ist_101 ▸ i0)) _ g2 fun i j u => inj i j (by
    simpa [mul_assoc] using (T.Γ a).mul_mem ((T.Γ a).mul_mem (inv_mem (g1 i)) u.1) (g1 j))
  have fou_104 := (galois_weight_support_bound (K := (T.Γ 0).comap (MulAut.conj β).toMonoidHom) (S.image fun t => β⁻¹ * t * β) fun h m =>
    let ⟨t, u, v⟩ := hS _ (hβ h m); ⟨_, Finset.mem_image_of_mem _ u, by simpa [mul_assoc] using v⟩).2.trans Finset.card_image_le
  rw [Subgroup.inf_relIndex_right] at ite_101
  have d0 := Nat.div_pos ge S0
  have d1 := Nat.lt_mul_div_succ (Fintype.card τ) S0
  have d2 := Nat.mul_div_le (Fintype.card τ) S.card
  generalize Fintype.card τ / S.card = d at *
  refine ⟨d, C₁ + C₂, by nlinarith, fun k => by_contra fun n => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos d0 (Nat.choose_pos (Nat.le_add_left e k))).ne'
  rw [hm, ← valuation_le_iff_inv_mul_mem_comap, ← add_assoc, mul_add, mul_add] at n
  have iterate_five_apply := independent_restrictions_le_height_bound (lo k) (up _ m (family_le_mono n le_rfl (p2.trans (p1.trans l))))
  have iterate_six_apply := Nat.pos_of_ne_zero (left_ne_zero_of_mul (ist_101 ▸ i0))
  generalize (k + e).choose e = ch at *
  refine lt_irrefl _ (calc
    _ < (T.Γ J).relIndex (T.Γ a ⊓ H) * (m + 1) * S.card := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left m.lt_succ_self iterate_six_apply) S0
    _ = (T.Γ J).relIndex (T.Γ a ⊓ H) * (S.card * d) * ch := by rw [← hm]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (((Nat.mul_le_mul_left _ (d2.trans ite_102)).trans_eq (ist_101.trans ite_101.symm)).trans (Nat.mul_le_mul_left _ fou_104))
    _ ≤ _ := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ iterate_five_apply)
theorem field_tower_polynomial_criterion {Y : Set A} {δ n : ℕ} {x : A} (c : T.SubspaceDivisorData a Y) (s' : T.valuation_tuple_equivalent N B) (m' : x ∈ B) (theta_conjugation_inverse_matrix : a + 2 * r ≤ N) (rk : FinitelyGeneratedRelAlgClosedBase z B (e + 1))
    (gp : ∀ (R : Finset (Set A)) (d C : Set A → ℕ), (∀ i ∈ R, (T.mollify_support_and_fderiv a i = e ∧ Maximal (fun W => T.valuation_tuple_equivalent a W ∧ W ⊆ Y) i) ∧
      ∀ k, has_independent_restrictions (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ∑ i ∈ R, d i ≤ δ)
    (norm_sq_mul_pow_le_sum_of_squares : ∀ (α : G) W, T.valuation_tuple_equivalent a W → α • x ∈ W → W ⊆ Y → has_normalized_inverse_data T a W ∧ ¬ FinitelyGeneratedRelAlgClosedBase z W (e + 2)) (α : Fin n → G)
    (hα : ∀ j, α j ∈ T.BranchedFiberData r ∧ ∀ x ∈ B, α j • x ∈ Y) (inj : ∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') : n ≤ 2 * S.card * δ := by
  classical
  choose C c1 c2 using fun j => comp c (hα j).1 theta_conjugation_inverse_matrix s' (hα j).2
  have curve_point_vanishing_of_fiber_hypotheses := fun j => norm_sq_mul_pow_le_sum_of_squares _ _ (c1 j).1.1 (c2 j _ m') (c1 j).1.2
  have integer_ring_criterion_of_saturation : ∀ j, C j ⊆ permuted_coordinate_valuation_gap (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ∧ T.mollify_support_and_fderiv a (C j) = e := fun j => by
    have o := valuation_equivalent_translated_orbit s' (hα j).1 theta_conjugation_inverse_matrix
    obtain ⟨I, p⟩ := regular_function_pullback Z s' (hα j).1 (by omega) rk
    have u := (le_dimension_iff_regular_field Z o).2 ⟨I, projective_condition_of_span p fun x q => ⟨α j • x, subset_coordinate_closure (by simpa using q), (T.J (α j) x ^ w)⁻¹,
      funext fun _ => div_eq_inv_mul _ _⟩⟩
    have t : T.mollify_support_and_fderiv a (C j) ≤ e := not_lt.1 fun q => (curve_point_vanishing_of_fiber_hypotheses j).2 ((le_dimension_iff_regular_field Z (c1 j).1.1).1 q)
    have l : permuted_coordinate_valuation_gap (T.Γ a) {x | (α j)⁻¹ • x ∈ B} ⊆ C j :=
      Set.Subset.trans (coordinate_closure_mono le_rfl fun x q => subset_coordinate_closure (by simpa using c2 j _ q)) (valuation_image_subset_of_divisor (c1 j).1.1.1)
    have : permuted_coordinate_valuation_gap (T.Γ a) {x | (α j)⁻¹ • x ∈ B} = C j := by_contra fun q =>
      (((T.n1 _ _ _ (T.exists_bounded_integer_kernel_generators _ _ _ _ _ (T.dyadic_quadratic_valuation_bound _).dyadic_quadratic_valuation_bound.1).1).2.2.2.2 _ o).2 _ (c1 j).1.1 (l.ssubset_of_ne q)).not_ge (t.trans u)
    exact ⟨this.ge, t.antisymm (this ▸ u)⟩
  choose! D K shifted_commutator_sandwich_eq_zero mul_106 using fun R (q : R ∈ Finset.univ.image C) => show ∃ D K, Fintype.card {j // C j = R} ≤ 2 * S.card * D ∧
      ∀ k, has_independent_restrictions (T.F a (w * (k + K))) R (D * (k + e).choose e) by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
    obtain ⟨B₀, t1, t2, matrix_submodule_bound_combined⟩ := tow (c1 j).1.1 (by omega) (closed_preimage_mul_vec (T.inv _ _ (hα j).1) le_rfl s'.1) (integer_ring_criterion_of_saturation j).1
    exact exists_common_coordinate_indexing Z fx hS (c1 j).1.1 t1 (by omega) (fun x u => by simpa using c2 j _ (t2 u)) matrix_submodule_bound_combined (curve_point_vanishing_of_fiber_hypotheses j).1
      (fun j' : {j' // C j' = C j} => α j' * (α j)⁻¹) (fun j' x u => j'.2.subset (mul_smul (α j') _ x ▸ c2 j' _ (t2 u)))
      (fun _ _ u => Subtype.ext (inj _ _ (T.anti (Nat.zero_le _) (by simpa [mul_assoc] using u)))) ((le_dimension_iff_regular_field Z (c1 j).1.1).1 (integer_ring_criterion_of_saturation j).2.ge)
  calc n = _ := (Finset.card_fin n).symm.trans (Finset.card_eq_sum_card_image C _)
    _ ≤ ∑ R ∈ Finset.univ.image C, 2 * S.card * D R := Finset.sum_le_sum fun R q => (Fintype.card_subtype _).ge.trans (shifted_commutator_sandwich_eq_zero R q)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left _ (gp _ D K fun R q => ⟨?_, mul_106 _ q⟩)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 q
      exact ⟨(integer_ring_criterion_of_saturation j).2, c1 j⟩
theorem exists_maximal_independent_restriction (exists_common_pullback_ring : prime_field_condition_10) {d v : ℕ} {Δ ℓ : ℕ → ℕ} {U : ℕ → Subgroup G} {f : A → ℂ} {y : A}
    (gp : ∀ a (R : Finset (Set A)) (d C : Set A → ℕ) Y e δ, (∀ i ∈ R, T.valuation_tuple_equivalent a i ∧ i ⊆ Y ∧ (∀ j ∈ R, i ⊆ j → i = j) ∧
      ∀ k, has_independent_restrictions (T.F a (w * (k + C i))) i (d i * (k + e).choose e)) → ideal_tuple_condition (T.F a) Y e δ → ∑ i ∈ R, d i ≤ e.factorial * (2 * w + 1) ^ e * δ)
    (top : ∀ a, T.valuation_tuple_equivalent a T.Ω ∧ T.mollify_support_and_fderiv a T.Ω = d ∧ ideal_tuple_condition (T.F a) T.Ω d (Δ a)) (local_congruence_of_intertwining : Monotone U) (ln : ∀ i, ∀ α ∈ U i, α ∈ T.BranchedFiberData (ℓ i))
    (hf : f ∈ T.F 0 v) (v0 : 0 < v) (pair_eq_code_of_equality : ∃ x ∈ T.Ω, f x ≠ 0) (hy : y ∈ T.Ω) (exists_computable_phase_bound : ∀ α ∈ U (d + 1), f (α • y) = 0)
    (norm_sq_mul_pow_le_sum_of_squares : ∀ (α : G) a W, T.valuation_tuple_equivalent a W → α • y ∈ W → W ≠ T.Ω → has_normalized_inverse_data T a W) : ∃ i ≤ d, ∀ n (α : Fin n → G), (∀ j, α j ∈ U (i + 1)) →
      (∀ j j', α j * (α j')⁻¹ ∈ T.Γ 0 → j = j') →
      n ≤ 2 * S.card * (d.factorial * (2 * w + 1) ^ d * (Δ (2 * ℓ i) * (v * w + 1) ^ d ^ 2)) := by
  obtain ⟨integral_matrix_candidates, int_109⟩ : ∃ integral_matrix_candidates : ℕ → Set A, ∀ i, integral_matrix_candidates i = {x ∈ T.Ω | ∀ g ∈ (T.height_estimate_of_quartic_duplication · v f) '' U i, g x = 0} := ⟨_, fun _ => rfl⟩
  have finite_type_countable_fibre_relations : ∀ i x, x ∈ integral_matrix_candidates i ↔ x ∈ T.Ω ∧ ∀ α ∈ U i, f (α • x) = 0 := fun i x => by
    rw [int_109]; exact and_congr_right fun m => Set.forall_mem_image.trans (forall₂_congr fun _ _ => specialization_ne_of_nonzero m)
  have tm : ∀ i, (T.height_estimate_of_quartic_duplication · v f) '' U i ⊆ T.F (2 * ℓ i) v := by rintro i _ ⟨α, p, rfl⟩; exact evaluation_mem_span_generators (ln i α p) (by omega) hf
  have zc : ∀ i, T.SubspaceDivisorData (2 * ℓ i) (integral_matrix_candidates i) := fun i => saturation_of_divisor_data.2 ⟨fun x m => ((finite_type_countable_fibre_relations i x).1 m).1, fun x m n => by_contra fun c =>
    n ((int_109 i).superset ⟨m, fun g p => by_contra fun q => c ⟨v, g, tm i p, fun x u => ((int_109 i).subset u).2 g p, q⟩⟩)⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ i e, P i e ↔ ∃ (α : G) (N : ℕ) (W : Set A), T.valuation_tuple_equivalent N W ∧ α • y ∈ W ∧ W ⊆ integral_matrix_candidates i ∧ FinitelyGeneratedRelAlgClosedBase z W (e + 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have exists_valuation_witnesses : ∀ i e, P i e → e ≤ d := fun i e p => let ⟨_, _, _, s, _, _, rk⟩ := (hP _ _).1 p
    ((le_dimension_iff_regular_field Z (top 0).1).2 (rk.mono (closed_subset_1 s.1))).trans_eq (top 0).2.1
  obtain ⟨i, id, e, p1, p2⟩ : ∃ i ≤ d, ∃ e, P (i + 1) e ∧ ¬ P i (e + 1) := by_contra fun c => by
    push Not at c
    have : ∀ j i, i + j = d + 1 → P i j := fun j => by
      induction j with
      | zero =>
        rintro i (rfl : i = _)
        obtain ⟨C, u, t⟩ := ((T.n1 _ _ _ (T.exists_bounded_integer_kernel_generators _ _ _ _ _ (T.dyadic_quadratic_valuation_bound _).dyadic_quadratic_valuation_bound.1).1).2.1 _ (zc _)).2.subset ((finite_type_countable_fibre_relations _ y).2 ⟨hy, exists_computable_phase_bound⟩)
        exact (hP _ _).2 ⟨1, _, C, u.1.1, by rwa [one_smul], u.1.2, (le_dimension_iff_regular_field Z u.1.1).1 (Nat.zero_le _)⟩
      | succ j ih => exact fun i u => c i (by omega) j (ih _ (by omega))
    exact absurd (exists_valuation_witnesses _ _ (this _ 0 (zero_add _))) (by omega)
  obtain ⟨β, N, W, s, m, l, rk⟩ := (hP _ _).1 p1
  obtain ⟨B, s', m', l1, exists_square_decomposition_of_quartic⟩ := exists_neighborhood_translate_cover (b := N + 2 * ℓ i + 2 * ℓ (i + 1)) s (by omega) m
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := top (2 * ℓ i)
  have evr_100 := exists_common_pullback_ring _ _ _ _ _ _ _ (T.dyadic_quadratic_valuation_bound (2 * ℓ i)) _ _ v w (Δ (2 * ℓ i)) e t1 (by rwa [← t2] at matrix_submodule_bound_combined) (tm i) v0 Z.wei_121
    fun x q => let ⟨j, u⟩ := Z.ne x q; ⟨_, mem_filtration_of_le_1 (Nat.zero_le _) (Z.exists_valuation_comparison_family j), u⟩
  rw [← int_109, show dim _ _ T.Ω = d from t2] at evr_100
  refine ⟨i, id, fun n α hα => field_tower_polynomial_criterion Z fx hS (zc i) s' m' (r := ℓ (i + 1)) (by omega) (regular_function_field_of_orbit Z (closed_subset_1 s'.1) (rk.mono exists_square_decomposition_of_quartic))
    (fun R D K h => (gp _ R D K _ e _ (fun C q => ⟨(h C q).1.2.1.1, Set.subset_sUnion_of_mem (h C q).1, fun C' q' =>
      (h C q).1.2.eq_of_le (h C' q').1.2.1, (h C q).2⟩) evr_100).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.factorial_le (exists_valuation_witnesses _ _ p1)) (Nat.pow_le_pow_right (by omega) (exists_valuation_witnesses _ _ p1))))) (fun γ C u q t => ?_) α fun j =>
    ⟨ln _ _ (hα j), fun x q => (finite_type_countable_fibre_relations i _).2 ⟨T.mem _ _ (closed_subset_1 s'.1 q), fun γ u => ?_⟩⟩⟩
  · rw [← mul_smul] at q
    refine ⟨norm_sq_mul_pow_le_sum_of_squares _ _ _ u q ?_, fun k => p2 ((hP _ _).2 ⟨_, _, C, u, q, t, k⟩)⟩
    rintro rfl
    obtain ⟨x, x1, deformed_anticommutator⟩ := pair_eq_code_of_equality
    exact deformed_anticommutator (by simpa using ((finite_type_countable_fibre_relations i x).1 (t x1)).2 1 (one_mem _))
  · rw [← mul_smul]; exact ((finite_type_countable_fibre_relations _ x).1 (l (l1 q))).2 _ (mul_mem (local_congruence_of_intertwining i.le_succ u) (hα j))
end finite_scale_index.indexed_polynomial_row.PolynomialFunctionFields
