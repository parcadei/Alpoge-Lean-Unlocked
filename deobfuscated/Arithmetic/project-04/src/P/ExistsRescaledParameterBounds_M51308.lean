import P.ArithmeticFunctionFamily_M32806
import P.MapPowAndAevalOfMapMulRight_M81997
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuationBasis.V
open ValuedFieldExtensions_6 Submodule Set Filter UniformBounds_1 UniformBounds_1.DifferentialGenerators ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
variable {Ω R κ ι : Type} [Field Ω] [Field R] [Algebra Ω R]
theorem one' (J : (κ → R) → R) {W Y : Finset R} (mixed_anticommutator_eq_scaled_delta : 1 ∈ Y) {M m q : ℕ} {x : Fin M → R} {A : Submodule Ω R}
    (hA : ∀ t u, t ≠ 0 → (∀ o : Option κ, t * o.elim 1 u ∈ range x) → t ^ q * J u ∈ A) (hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ Y, (∏ w ∈ T, w) * μ = a) {s : R}
    (h : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ∃ (u : κ → R) (a : R), a * J u ^ m = s ∧ (a ∈ O ∧ a ∈ W) ∧ ∀ i, u i ∈ O ∧ u i ∈ W) :
    ∀ᶠ N in atTop, span Ω {s} * span Ω (range x) ^ (N + m * q) ≤ A ^ m * span Ω (range x) ^ N := by
  classical
  let T := span Ω (range x) ^ (m * q + 1) ⊓ (A ^ m * span Ω (range x)).comap (LinearMap.mulLeft Ω s)
  have a := ValuedFieldExtensions_3.DifferentialGeneratingSystem.complex_binary_matrix.number_field_evaluation_estimate (T := T) (s := m * q + 1) (x := x) fun j => ValuedFieldExtensions_3.DifferentialGeneratingSystem.complex_binary_matrix.tendsto_of_flat_valuation_transfer _ inf_le_left fun O o _ => by
    obtain ⟨u, a, e, ha, hu⟩ := h O o
    obtain ⟨μ, h_loc_15945, h_le_2220⟩ := Y.exists_max_image O.valuation ⟨1, mixed_anticommutator_eq_scaled_delta⟩
    obtain ⟨T', t1, μ', m', t2⟩ := (hx _).1 (mem_range_self j)
    set t := (∏ w ∈ W.filter (· ∉ O), w) * μ with ht
    have t0 : t ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w k z => (Finset.mem_filter.1 k).2 (z ▸ O.zero_mem)) fun z => by simpa [z] using h_le_2220 1 mixed_anticommutator_eq_scaled_delta
    have r1 : t ∈ range x := (hx _).2 ⟨_, Finset.filter_subset _ _, μ, h_loc_15945, rfl⟩
    have r2 : ∀ w, w ∈ O ∧ w ∈ W → t * w ∈ range x := fun w k => (hx _).2 ⟨insert w (W.filter (· ∉ O)),
      Finset.insert_subset k.2 (Finset.filter_subset _ _), μ, h_loc_15945, by rw [Finset.prod_insert fun l : w ∈ W.filter (· ∉ O) => (Finset.mem_filter.1 l).2 k.1, mul_assoc, mul_comm]⟩
    have add_le_mul_add_div : ∀ o : Option κ, t * o.elim 1 u ∈ range x := fun o => by
      rcases o with _ | i
      · exact (mul_one t).symm ▸ r1
      · exact r2 _ (hu i)
    have mul_pow_add_sq_le := hA t u t0 add_le_mul_add_div
    refine ⟨t ^ (m * q + 1), ⟨pow_mem_pow _ (subset_span r1) _, ?_⟩, ?_⟩
    · show s * t ^ (m * q + 1) ∈ A ^ m * span Ω (range x)
      rw [show s * t ^ (m * q + 1) = (t ^ q * J u) ^ m * (t * a) by rw [← e]; ring]
      exact mul_mem_mul (pow_mem_pow _ mul_pow_add_sq_le m) (subset_span (r2 a ha))
    · rw [map_pow, ← t2, ht, map_mul, map_mul]
      exact pow_le_pow_left' (mul_le_mul' (valuation_prod_le_filtered_prod O t1) (h_le_2220 _ m')) _
  obtain ⟨c, a⟩ := eventually_atTop.1 a
  refine eventually_atTop.2 ⟨c + 1, fun n k => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [show n + 1 + m * q = m * q + 1 + n by omega, pow_succ' (span Ω (range x)) n, ← mul_assoc]
  refine (mul_le_mul' le_rfl (a n (by omega))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' (mul_le.2 fun b hb v wed_100 => ?_) le_rfl
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hb
  rw [smul_mul_assoc]
  exact smul_mem _ _ wed_100.2

theorem exists_rescaled_parameter_bounds {T V A S S' : Submodule Ω R} {N m c l J q : ℕ} (a : T * V ≤ S' ^ J * S ^ c) (p : S ^ c * V ^ (N + J * (l * q) + c * (m * q)) ≤ (A ^ m) ^ c * V ^ (N + J * (l * q)))
    (p' : S' ^ J * V ^ (N + J * (l * q)) ≤ (A ^ l) ^ J * V ^ N) : T * V ^ (N + (m * c + l * J) * q + 1) ≤ A ^ (m * c + l * J) * V ^ N := by
  rw [pow_succ', ← mul_assoc, show N + (m * c + l * J) * q = N + J * (l * q) + c * (m * q) by ring, pow_add A, pow_mul, pow_mul, mul_assoc (_ ^ c)]
  refine (mul_le_mul' a le_rfl).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl p).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl p'
variable [CharZero Ω] [Fintype κ] [DecidableEq κ] [Finite ι] {y : κ → R} {D : κ → Derivation Ω R R}
theorem frames (algebraic_descent_of_valuation_tests : UniformBounds_1.valuation_extension_hypothesis_7) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition y D) {m : ℕ} (m0 : 0 < m) (s : ι → R) (h : ∀ j, s j ∈ ThetaAdditionLaw D m) : ∃ W : Finset R, ∀ j (O : ValuationSubring R), (∀ c, algebraMap Ω R c ∈ O) →
    ∃ (u : κ → R) (a : R), a * eval_complexity_bound D u ^ m = s j ∧ (a ∈ O ∧ a ∈ W) ∧ ∀ i, u i ∈ O ∧ u i ∈ W := by
  choose U hU using fun j => ValuedFieldExtensions_3.Val.exists_finite_valuation_cover_2 (k := Ω) (fun (p : (κ → R) × R) O => p.2 * eval_complexity_bound D p.1 ^ m = s j ∧ p.2 ∈ O ∧ ∀ i, p.1 i ∈ O) fun O o => by
    obtain ⟨u, k, l⟩ := algebraic_descent_of_valuation_tests Ω R exists_valuation_comparison_family.fg κ y D exists_valuation_comparison_family m m0 _ (mem_valuation_submodule_iff.1 (h j)) O o
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨(u, a), insert a.1 (range u), (finite_range u).insert _, insert_subset a.2 (range_subset_iff.2 k),
      fun O' t => ⟨e, t (mem_insert _ _), fun i => t (mem_insert_of_mem _ (mem_range_self i))⟩⟩
  refine ⟨(finite_iUnion fun j => (U j).finite_toSet.biUnion fun p _ => (finite_range p.1).insert p.2).toFinset, fun j O o => ?_⟩
  obtain ⟨p, k, e, a, b⟩ := hU j O o
  exact ⟨p.1, p.2, e, ⟨a, (Finite.mem_toFinset _).2 (mem_iUnion.2 ⟨j, mem_biUnion k (.inl rfl)⟩)⟩, fun i => ⟨b i, (Finite.mem_toFinset _).2 (mem_iUnion.2 ⟨j, mem_biUnion k (.inr ⟨i, rfl⟩)⟩)⟩⟩
omit [CharZero Ω] in
theorem homogeneous_system_nonvanishing {W W' Y : Finset R} (mixed_anticommutator_eq_scaled_delta : 1 ∈ Y) (w : W' ⊆ W) {M m : ℕ} {x : Fin M → R} (hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ Y, (∏ w ∈ T, w) * μ = a) {s : ι → R}
    (h : ∀ j (O : ValuationSubring R), (∀ c, algebraMap Ω R c ∈ O) → ∃ (u : κ → R) (a : R), a * eval_complexity_bound D u ^ m = s j ∧ (a ∈ O ∧ a ∈ W') ∧ ∀ i, u i ∈ O ∧ u i ∈ W') :
    ∃ N, ∀ n ≥ N, ∀ l, map_aeval_eq_zero_of_ker_le Ω s ^ l * map_aeval_eq_zero_of_ker_le Ω x ^ (n + l * (m * (Fintype.card κ + 1))) ≤ (directional_polynomial_function_condition Ω (D ·) x ^ m) ^ l * map_aeval_eq_zero_of_ker_le Ω x ^ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun j => one' (eval_complexity_bound D) mixed_anticommutator_eq_scaled_delta (q := Fintype.card κ + 1) (A := directional_polynomial_function_condition Ω (D ·) x) (fun t u t0 r => by
    choose J blo_104 using r
    exact subset_span ⟨J, (congrArg (exists_auxiliary_polynomial_degree_bound (D ·)) (funext blo_104)).trans (det_scaled_derivations D t0 u)⟩) hx (m := m) (s := s j) fun O o =>
      let ⟨u, a, e, p, q⟩ := h j O o
      ⟨u, a, e, ⟨p.1, w p.2⟩, fun i => ⟨(q i).1, w (q i).2⟩⟩)
  refine ⟨N, fun n k l => iterate_power_inequality (fun n' k' => ?_) l⟩
  rw [show map_aeval_eq_zero_of_ker_le Ω s = ⨆ j, span Ω {s j} from span_range_eq_iSup, Submodule.iSup_mul]
  exact iSup_le (hN n' (k.trans k'))
omit [CharZero Ω] [Finite ι] in
theorem automorphism_pow_properties (g : R) (z : ι → R) (l : ℕ) {a : R} (h : a ∈ span Ω (range z) ^ l) : g ^ l * a ∈ map_aeval_eq_zero_of_ker_le Ω (fun j => g * z j) ^ l := by
  refine pow_le_pow_left' (show span Ω {g} * span Ω (range z) ≤ _ from (span_mul_span Ω _ _).trans_le (span_mono ?_)) l
    ((mul_pow (span Ω {g}) (span Ω (range z)) l).ge (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self g) l) h))
  rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨j, rfl⟩
theorem theta_addition_of_general_type (algebraic_descent_of_valuation_tests : UniformBounds_1.valuation_extension_hypothesis_7) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (exists_valuation_comparison_family : OrthogonalTripotentDecomposition y D) (z : ι → R) {l : ℕ} (analytic_at_of_local_condition : 0 < l) {g : R} (symmetric_shear_conjugation : g ≠ 0) (gt : GT.GeneralType_1 Ω R) (h : ∀ a ∈ insert 1 (range z), g * a ∈ ThetaAdditionLaw D l) :
    ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), PadicComplexRealization Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ map_aeval_eq_zero_of_ker_le Ω x := by
  classical
  obtain ⟨Z₀, int_109⟩ := id exists_valuation_comparison_family.fg
  obtain ⟨m, m0, f, pair_eq_code_of_equality, hf⟩ := (exi_138 Ω R exists_valuation_comparison_family.fg κ y D exists_valuation_comparison_family Z₀ Subtype.val).1 gt
  have sum_vanishes_iff_on_uniqueness_sets : IntermediateField.adjoin Ω (range (Subtype.val : Z₀ → R)) = ⊤ := by rw [← int_109]; exact congrArg _ Subtype.range_coe
  have sum_mul_vec_smul : range (Option.elim · 1 z) = insert 1 (range z) := Option.range_eq _
  obtain ⟨W₁, h₁⟩ := frames algebraic_descent_of_valuation_tests exists_valuation_comparison_family m0 (fun j : Option Z₀ => f * j.elim 1 Subtype.val) fun j => mem_valuation_submodule_iff.2 fun O d => mul_comm f _ ▸ (hf O d).smul (by
    refine mul_inv_le_one_of_le₀ ?_ zero_le
    rcases j with _ | j
    exacts [(map_one O.valuation).trans_le (one_le_height _ _), log_height_le_of_comparison _ _ j])
  obtain ⟨W₂, h₂⟩ := frames algebraic_descent_of_valuation_tests exists_valuation_comparison_family analytic_at_of_local_condition (fun j : Option ι => g * j.elim 1 z) fun j => h _ (sum_mul_vec_smul.le ⟨j, rfl⟩)
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient⟩ : ∃ W : Finset R, (∀ i, y i ∈ W) ∧ Z₀ ⊆ W ∧ W₁ ⊆ W ∧ W₂ ⊆ W := ⟨Finset.univ.image y ∪ Z₀ ∪ (W₁ ∪ W₂), fun i => by simp,
    Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_right, Finset.subset_union_right.trans Finset.subset_union_right⟩
  obtain ⟨M₀, x₀, -, r₀⟩ := (W.powerset.image fun T => ∏ w ∈ T, w).finite_toSet.fin_param
  obtain ⟨d, d0, hd⟩ := den (Z := span Ω (range fun j : Option Z₀ => j.elim 1 Subtype.val)) (subset_span ⟨none, rfl⟩) (fun i => subset_span ⟨some i, rfl⟩) sum_vanishes_iff_on_uniqueness_sets x₀
  obtain ⟨c, hc, c0⟩ := (hd.and (eventually_gt_atTop 0)).exists
  refine ⟨m * c, fun J => ?_⟩
  obtain ⟨Y, hY⟩ := (fg_span (R := Ω) ((finite_range z).insert 1)).pow J
  obtain ⟨M, x, -, reindex_sum_matrix⟩ := ((finite_range x₀).image2 (· * ·) (insert 1 Y).finite_toSet).fin_param
  have hx : ∀ a, a ∈ range x ↔ ∃ T ⊆ W, ∃ μ ∈ insert 1 Y, (∏ w ∈ T, w) * μ = a := fun a => by
    rw [reindex_sum_matrix, r₀]
    exact ⟨fun ⟨_, p, μ, q, e⟩ => let ⟨T, t, e'⟩ := Finset.mem_image.1 p; ⟨T, Finset.mem_powerset.1 t, μ, q, e' ▸ e⟩,
      fun ⟨T, t, μ, q, e⟩ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_powerset.2 t), μ, q, e⟩⟩
  have mixed_anticommutator_eq_scaled_delta := Finset.mem_insert_self 1 Y
  have x1 : ∀ w ∈ W, w ∈ range x := fun w k => (hx w).2 ⟨{w}, Finset.singleton_subset_iff.2 k, 1, mixed_anticommutator_eq_scaled_delta, by simp⟩
  have deformed_anticommutator : ∀ μ ∈ insert 1 Y, μ ∈ range x := fun μ k => (hx μ).2 ⟨∅, Finset.empty_subset _, μ, k, by simp⟩
  obtain ⟨N₁, c₁⟩ := homogeneous_system_nonvanishing mixed_anticommutator_eq_scaled_delta analytic_tensor_entry hx h₁
  obtain ⟨N₂, c₂⟩ := homogeneous_system_nonvanishing mixed_anticommutator_eq_scaled_delta invariant_period_coefficient hx h₂
  refine ⟨M, x, f ^ c * d * g ^ J, N₁ + N₂, ⟨insert_subset (deformed_anticommutator 1 mixed_anticommutator_eq_scaled_delta) (range_subset_iff.2 fun i => x1 _ (tez_100 i)), top_le_iff.1 (sum_vanishes_iff_on_uniqueness_sets.ge.trans (IntermediateField.adjoin.mono _ _ _
    (range_subset_iff.2 fun i => x1 _ (twm_100 i.2)))), mul_ne_zero (mul_ne_zero (pow_ne_zero c pair_eq_code_of_equality) d0) (pow_ne_zero J symmetric_shear_conjugation), Nat.add_pos_left (Nat.mul_pos m0 c0) _, ?_⟩,
    hY.ge.trans (span_mono fun μ k => deformed_anticommutator μ (Finset.mem_insert_of_mem k))⟩
  have a : span Ω {f ^ c * d * g ^ J} * map_aeval_eq_zero_of_ker_le Ω x ≤ map_aeval_eq_zero_of_ker_le Ω (fun j : Option ι => g * j.elim 1 z) ^ J * map_aeval_eq_zero_of_ker_le Ω (fun j : Option Z₀ => f * j.elim 1 Subtype.val) ^ c := by
    refine (span_mul_span Ω _ _).trans_le (span_le.2 ?_)
    rintro _ ⟨_, rfl, b, p, rfl⟩
    obtain ⟨_, ⟨i, rfl⟩, μ, q, rfl⟩ := reindex_sum_matrix.le p
    have r : μ ∈ span Ω (range (Option.elim · 1 z)) ^ J := by
      rw [sum_mul_vec_smul]
      rcases Finset.mem_insert.1 q with rfl | q
      exacts [by simpa only [one_pow] using pow_mem_pow (span Ω (insert 1 (range z))) (subset_span (.inl rfl)) J, hY.le (subset_span q)]
    show f ^ c * d * g ^ J * (x₀ i * μ) ∈ _
    rw [show f ^ c * d * g ^ J * (x₀ i * μ) = g ^ J * μ * (f ^ c * (d * x₀ i)) by ring]
    exact mul_mem_mul (automorphism_pow_properties g _ J r) (automorphism_pow_properties f _ c (hc i))
  exact exists_rescaled_parameter_bounds a (c₁ _ (by omega) c) (c₂ _ (by omega) J)
end UniformPoints_1.ValuationBasis.V
