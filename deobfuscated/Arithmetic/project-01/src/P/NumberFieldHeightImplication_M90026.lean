import P.HeightBoundOfMulLe_M20112
import P.ExistsGeometricBoundOfGenerators_M01388
import P.MatrixBoundOfFourDvd_M44555

namespace NumberFieldEmbeddings_1

open Eff_100 Height Module NumberField

def iterated_family_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N n : ℕ) : ℕ :=
  let d := polynomial_complexity_bound_10 g k N n
  let c := polynomial_complexity_bound_of_double_sum e C g k N (cardinality_bound g N) d * (n + 1)
  (c + (1 + c) * elimination_height_bound g N d (1 + c * 2 + 4 ^ g * d) ^ 2 + 1) * d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N n c c' : ℕ} {p : ℤ → Prop}

theorem integer_predicate_bound.mono (h : integer_predicate_bound g k N n c p) (hc : c ≤ c') : integer_predicate_bound g k N n c' p :=
  fun K _ A σ m X P z η a b d f q => by
    obtain ⟨L, f₁, f₂, i, y, r, deg, le⟩ := h K A σ m X P z η a b d f q
    have : 0 < c * η := by linarith [logHeight_nonneg y]
    exact ⟨L, f₁, f₂, i, y, r, deg.trans hc, le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc)
      (pos_of_mul_pos_right this c.cast_nonneg).le)⟩

theorem number_field_height_implication (level : uniform_curve_bound g N) (h : ∀ (K : Equ_100) [NumberField K] (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (o : PeriodValueModel g N L) η, finrank ℚ L ≤ polynomial_complexity_bound_10 g k N n →
      p (discr K) → o.period_value_model_condition η → (∀ e C c, NumberFieldPolynomials_2.degree_coefficient_bounds e C → tangent_log_height_inequality g N c → logHeight (o.y 0) ≤
        polynomial_complexity_bound_of_double_sum e C g k N c (polynomial_complexity_bound_10 g k N n) * (η + 1 + Real.log |(discr K : ℝ)|)) →
      1 + logHeight (o.y 0) ≤ c * η) : integer_predicate_bound g k N n ((c + 1) * polynomial_complexity_bound_10 g k N n) p := by
  intro K _ A σ m X P z η hK hp dense hz finrank_span_aeval_le
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) level.2.1).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) level.2.2)
  obtain ⟨L, f₁, f₂, _, _, Y, deg, h_mem_2487, -, rfl⟩ := X.exists_number_field_for_ratio_cover N₀ (.trans (by decide) level.2.2) hK dense hz
  obtain ⟨o, D, e₁, e₂, -, field_condition_of_adjoint_spectrum, value, filtered_piece_le_homogeneous_image⟩ := Y.exists_extension_height_data N₀ even
  replace field_condition_of_adjoint_spectrum := field_condition_of_adjoint_spectrum η finrank_span_aeval_le
  have h_loc_230 : 0 ≤ η := nonneg_of_mul_nonneg_right field_condition_of_adjoint_spectrum.nonneg_of_invariant_approximation (Nat.cast_pos.2 finrank_pos)
  refine ⟨L, f₁, f₂, o.i, o.y 0, by rw [← h_mem_2487, ← e₁, ← o.weight_zero_of_lifted_basis]; exact o.torsion_subgroup_reduction 0,
    deg.trans (Nat.le_mul_of_pos_left _ c.succ_pos), (h K L o _ deg hp field_condition_of_adjoint_spectrum fun e C c pow_dvd_of_mem_sup_span local_exponent_sum_sub_correction =>
      o.period_frame_degree_bound pow_dvd_of_mem_sup_span local_exponent_sum_sub_correction N₀ even Y.ne_zero deg e₁ e₂ D value filtered_piece_le_homogeneous_image field_condition_of_adjoint_spectrum).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  gcongr
  · exact c.le_succ
  · exact (Nat.le_mul_of_pos_left _ finrank_pos).trans ((finrank_mul_finrank ℚ K L).trans_le deg)

theorem galois_discriminant_bound (pow_dvd_of_mem_sup_span : NumberFieldPolynomials_2.degree_coefficient_bounds e C) (level : uniform_curve_bound g N) (k n : ℕ) :
    integer_predicate_bound g k N n (iterated_family_bound e C g k N n) (·.natAbs ≤ n) :=
  number_field_height_implication level fun K _ L _ _ _ _ o η deg hp field_condition_of_adjoint_spectrum h => field_condition_of_adjoint_spectrum.period_value_height_bound level.1
    (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) level.2.1).ne'
    (even_iff_two_dvd.2 (.trans (by decide) level.2.2)) deg
    ((h e C _ pow_dvd_of_mem_sup_span (mat_108 level.2.1 (.trans (by decide) level.2.2))).trans (by
      have : Real.log |(discr K : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 hp)
      rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
      gcongr
      nlinarith [mul_nonneg n.cast_nonneg field_condition_of_adjoint_spectrum.nonneg_of_invariant_approximation]))

open ArithmeticAnalysis in
private theorem computable_cardinality_bound : Computable₂ cardinality_bound := by
  have h₁ : Computable period_matrix_size_bound := by
    unfold period_matrix_size_bound
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => tower_constants_binary_op (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (wed_100 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold tower_constants_binary_op
    generalize period_matrix_size_bound = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => exponent_bound_1 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold exponent_bound_1
    fun_prop
  exact computable_polynomial_complexity.comp (h₃ _ _ (h₂ _ _ .fst .snd) .fst)

attribute [local irreducible] Computable in
theorem computable_galois_degree_bound (he : Computable e) (hC : Computable₂ C) {α : Type} [Primcodable α] {g k N t : α → ℕ}
    (hg : Computable g) (hk : Computable k) (hN : Computable N) (ht : Computable t) :
    Computable fun x => iterated_family_bound e C (g x) (k x) (N x) (t x) := by
  have name {f : α → ℕ} (h : Computable f) : ∃ u : α → ℕ, Computable u ∧ ∀ x, f x = u x := ⟨f, h, fun _ => rfl⟩
  obtain ⟨d, hd, exists_valuation_witnesses⟩ := name (f := fun x => polynomial_complexity_bound_10 (g x) (k x) (N x) (t x))
    (by unfold polynomial_complexity_bound_10; fun_prop)
  obtain ⟨n, hn, en⟩ := name (f := fun x => galois_matrix_bound (g x) (k x) (N x) (d x))
    (by unfold galois_matrix_bound polynomial_level_bound; fun_prop)
  obtain ⟨s, hs, eval_sum_smul_basis⟩ := name (f := fun x => alternating_expansion_bound (n x)) (by unfold alternating_expansion_bound; fun_prop)
  obtain ⟨b, hb, antilinear_part_eq⟩ := name (f := fun x => integral_degree_bound_of_estimates e (n x) (s x * d x + 1))
    ((NumberFieldPolynomials_6.computable_field_bound_of_components he).comp (by fun_prop))
  obtain ⟨u, hu, map_partial_sum⟩ := name (f := fun x => ∑ t ∈ Finset.range (d x + 1), ∑ m ∈ Finset.range (b x), C m t)
    (show Computable fun x => ((List.range (d x + 1)).map fun t => ((List.range (b x)).map (C · t)).sum).sum from
      ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (by fun_prop) (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (ind_102.val_166.exists_preimage_of_polynomial_relation (hb.comp .fst))
        (hC.comp .snd (Computable.snd.comp .fst))))))
  obtain ⟨w, hw, weighted_idempotent_presentation⟩ := name (computable_cardinality_bound.comp hg hN)
  obtain ⟨m, hm, em⟩ := name (f := fun x => polynomial_order_bound (g x) (2 * k x) ((b x + n x * n x) * (d x * N x ^ 2)))
    (by unfold polynomial_order_bound; fun_prop)
  obtain ⟨c, hc, aeval_tower_eq_eval_map⟩ := name (f := fun x => polynomial_complexity_bound_of_double_sum e C (g x) (k x) (N x) (w x) (d x) * (t x + 1)) (by
    simp only [polynomial_complexity_bound_of_double_sum, scaled_integral_degree_bound, alternating_expansion_integral_degree_bound, galois_matrix_bound_2, en, eval_sum_smul_basis, antilinear_part_eq, map_partial_sum, em]
    fun_prop)
  obtain ⟨z, hz, specialize_integer_variables⟩ := name (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (computable_integer_tuple_list.comp
    (g := fun x => 3 ^ (1 + c x * 2 + 4 ^ g x * d x + d x)) (by fun_prop)) (h := fun _ => List.length)
      (Computable.list_length.comp .snd)))
  simp only [iterated_family_bound, elimination_height_bound, polynomial_order_bound, exists_valuation_witnesses, weighted_idempotent_presentation, aeval_tower_eq_eval_map, specialize_integer_variables]
  fun_prop

theorem galois_bound_computable : arithmetic_geometry_condition_23 := by
  refine ⟨fun ⟨_, _, h⟩ g k N n level => ⟨_, galois_discriminant_bound h level k n⟩, fun ⟨e, C, he, hC, h⟩ => ?_,
    fun h g k N d level => ?_⟩
  · have sum {α : Type} [Primcodable α] {f : α × ℕ → ℕ} {t : α → ℕ} (hf : Computable f) (ht : Computable t) :
        Computable fun x => ((List.range (t x + 1)).map fun i => f (x, i)).sum :=
      ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map (by fun_prop) hf)
    refine ⟨_, sum (sum (sum (computable_galois_degree_bound he hC (g := (·.1.1.2)) (k := (·.1.2)) (t := (·.1.1.1))
      (by fun_prop) (by fun_prop) .snd (by fun_prop)) (Computable.fst.comp .fst)) .fst) .id,
      fun g k N n le level => (galois_discriminant_bound h level k n).mono ?_⟩
    refine le_trans ?_ (le_sum_range_of_le _ (show g ≤ n by omega))
    refine le_trans ?_ (le_sum_range_of_le _ (show k ≤ n by omega))
    exact le_sum_range_of_le (iterated_family_bound e C g k · n) (show N ≤ n by omega)
  · obtain ⟨c, hc⟩ := (number_field_polynomial_condition_valid g N _ level.1 level.2.1 (.trans (by decide) level.2.2)).1 h
    exact ⟨_, number_field_height_implication level fun _ _ L _ _ _ _ o η deg _ field_condition_of_adjoint_spectrum _ => hc L o η deg trivial field_condition_of_adjoint_spectrum⟩

end NumberFieldEmbeddings_1
