import P.MatrixDescentOfGenerators_M50056

namespace w_arith.LevelSeven_1
open w_arith.PolyValuations Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem mem_generated_set_mono {N M : ℕ} (h : N ≤ M) {L : List F} {g : F} : g ∈ bounded_multi_indices N L → g ∈ bounded_multi_indices M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem inv_mem_bounded_indices {N : ℕ} {L : List F} {g : F} : g ∈ bounded_multi_indices N L → g⁻¹ ∈ bounded_multi_indices N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem bounded_indices_pow {N : ℕ} {L : List F} {g : F} (n : ℕ) : g ∈ bounded_multi_indices N L → g ^ n ∈ bounded_multi_indices (N * n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i * n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem mul_mem_bounded_multi_indices {N M : ℕ} {L : List F} {g h : F} (symmetric_shear_conjugation : g ≠ 0) :
    g ∈ bounded_multi_indices N L → h ∈ bounded_multi_indices M L → g * h ∈ bounded_multi_indices (N + M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e + f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have : e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 symmetric_shear_conjugation i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm

theorem log_deriv_ratio_mem_relations_1 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : exists_integral_adjoint_separator D (u i / u j) ∈ exists_finite_bihomogeneous_relations D δ u := by
  unfold exists_finite_bihomogeneous_relations
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

noncomputable def bounded_aeval_of_common_denominator (D : Derivation K F F) (u : Fin 4 → F) (i j n : Fin 4) : F :=
  (u n)⁻¹ ^ 2 * (u i * (u j * exists_integral_adjoint_separator D (u i / u j) ^ 7))
theorem valuation_approximation_eq {w : Valuation F Γ} {u : Fin 4 → F} {n : Fin 4} (h : w (u n) = n746359 w u) (i j : Fin 4) :
    pp D w u i j = w (bounded_aeval_of_common_denominator D u i j n) := by
  unfold pp bounded_aeval_of_common_denominator
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem denominator_mem_bounded_indices (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j n : Fin 4) :
    bounded_aeval_of_common_denominator D u i j n ∈ bounded_multi_indices 11 (exists_finite_bihomogeneous_relations D δ u) :=
  have m := fun i => mem_generated_set_of_mem_list one_pos (coordinate_mem_relation_space D δ u i)
  mul_mem_bounded_multi_indices (N := 1 * 2) (M := 1 + (1 + 1 * 7)) (by simp [hu]) (bounded_indices_pow 2 (inv_mem_bounded_indices (m n)))
    (mul_mem_bounded_multi_indices (hu i) (m i) (mul_mem_bounded_multi_indices (hu j) (m j) (bounded_indices_pow 7 (mem_generated_set_of_mem_list one_pos (log_deriv_ratio_mem_relations_1 δ u i j)))))
theorem scale_weight_bound_1 (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ f670928 D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem exists_maximal_coordinate_minor {u : Fin 4 → F} (s : Com_101 D u) (w : Valuation F Γ) : ∃ i j n, w (u n) = n746359 w u ∧
    f670928 D w u = w (bounded_aeval_of_common_denominator D u i j n) ∧ bounded_aeval_of_common_denominator D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_tuple_max_index w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e : f670928 D w u = w (bounded_aeval_of_common_denominator D u c.1 c.2 n) := hc.trans (valuation_approximation_eq hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.mat_109
  have := scale_weight_bound_1 (D := D) w u i j
  rw [e, z, valuation_approximation_eq hn] at this
  simp [bounded_aeval_of_common_denominator, exists_integral_adjoint_separator, s.ne, h] at this
theorem height_eq_maximal_eval {u : Fin 4 → F} {w : Valuation F Γ} {i j n} (hn : w (u n) = n746359 w u)
    (h : ∀ k l, w (bounded_aeval_of_common_denominator D u k l n) ≤ w (bounded_aeval_of_common_denominator D u i j n)) : f670928 D w u = w (bounded_aeval_of_common_denominator D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (valuation_approximation_eq hn c.1 c.2).trans_le (h _ _)) ((valuation_approximation_eq hn i j).symm.trans_le (scale_weight_bound_1 w u i j))

theorem derivative_order_drop_le_one {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : sum_109 (v (u n)) = sum_109 (n746359 v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g))
    (f : ∀ i, valuation_pow_degree_le_of_total_degree_le v u i = 0 ∨ 7 ≤ valuation_pow_degree_le_of_total_degree_le v u i) (n0 : bounded_aeval_of_common_denominator D u i j n ≠ 0) : 0 ≤ sum_109 (v (bounded_aeval_of_common_denominator D u i j n)) := by
  have zero_dependent_over_transport : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := fun z => n0 (by simp [bounded_aeval_of_common_denominator, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => zero_dependent_over_transport (by simp [exists_integral_adjoint_separator, z])
  have tendsto_inv_pow_at_top_zero := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → sum_109 (v (a * b)) = sum_109 (v a) + sum_109 (v b) := fun a b ha hb => by
    rw [map_mul, mul_103 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → sum_109 (v (a ^ k)) = k * sum_109 (v a) := fun a k ha => by
    rw [map_pow, sum_compl_coordinates_pow (by simpa)]
  have a1 := M _ _ tendsto_inv_pow_at_top_zero (hu j)
  have a2 := M _ _ zero_dependent_over_transport tendsto_inv_pow_at_top_zero
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show exists_integral_adjoint_separator D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ tendsto_inv_pow_at_top_zero] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, order_one_of_is_big_o] at a3
  have := h1 _ d0; have group_action_of_lie_data := f i; have fj := f j
  unfold valuation_pow_degree_le_of_total_degree_le at group_action_of_lie_data fj
  rw [bounded_aeval_of_common_denominator, M _ _ (by simp [hu]) (by simp [hu, zero_dependent_over_transport]), M _ _ (hu i) (by simp [hu, zero_dependent_over_transport]), M _ _ (hu j) (by simp [zero_dependent_over_transport]),
    P _ _ (inv_ne_zero (hu n)), P _ _ zero_dependent_over_transport]
  push_cast; omega

theorem number_field_polynomial_condition_215 : polynomial_condition_of_eval_height_bound := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub : ∀ δ q, valuation_monomial_lt_comparison D δ u ⊆ valuation_locus D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont : ∀ x d, f670928 D ((C.S x).w d) u ≠ 0 ∧ eta_100 (f670928 D ((C.S x).w d) u) = eta_100 (f670928 D (C.S x).wei_121 u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := exists_maximal_coordinate_minor s ((C.S x).w d)
    rw [e, height_eq_maximal_eval (valuation_max_four_eq.2 fun k => DirectionalValuationData.weight_gap_mono _ d (valuation_max_four_eq.1 hn k)) fun k l =>
      DirectionalValuationData.weight_gap_mono _ d ((valuation_approximation_eq hn k l).symm.trans_le ((scale_weight_bound_1 _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop : ∀ x, (∀ d, 0 ≤ sum_109 (f670928 D ((C.S x).w d) u)) → ¬ TranslatedFrame u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.empty_set_condition x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).mul_vec_projection b.1
    obtain ⟨i, j, n, -, e, n0⟩ := exists_maximal_coordinate_minor s (C.S x).wei_121
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (weight_le_of_valuation_le (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).sum_compl_eq_zero_1]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.mat_109 s hB
  obtain ⟨d0⟩ := C.differentiable_on_fderiv_apply s hB x
  obtain ⟨Y, -, h_loc_11384, hY⟩ := C.max (fun e => f670928 D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := exists_maximal_coordinate_minor s (C.S x).wei_121
      have le : ∀ a, sum_109 (f670928 D ((C.S x).w a) u) ≤ sum_109 ((C.S x).w a (bounded_aeval_of_common_denominator D u i j n)) := fun a => by
        have := (valuation_approximation_eq (directional_max_of_base_max s.ne _ (stop x h) hn a) i j).symm.trans_le (scale_weight_bound_1 (D := D) _ u i j)
        rw [weight_le_of_valuation_le (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (eq_zero_of_finsum_nonpos ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := exists_maximal_coordinate_minor s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr : ∀ a b : F, b ≠ 0 → b⁻¹ * a ∈ valuation_monomial_lt_comparison D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b exi_122 hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := height_eq_maximal_eval (valuation_max_four_eq.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ quotient_mem_bounded_indices (by norm_num)
        (coordinate_mem_relation_space D _ u k) (coordinate_mem_relation_space D _ u n) (s.ne n)) (valuation_max_four_eq.1 hn k)) fun k l => tr _ _ n0
          (mem_generated_set_mono (by norm_num) (mul_mem_bounded_multi_indices (inv_ne_zero n0) (inv_mem_bounded_indices (denominator_mem_bounded_indices _ s.ne i j n)) (denominator_mem_bounded_indices _ s.ne k l n)))
          ((valuation_approximation_eq hn k l).symm.trans_le ((scale_weight_bound_1 _ u k l).trans h.le))
      rw [h, h']
      exact C.valuation_sub_lt_one_of_edge he (sub _ _ (mem_generated_set_mono (by norm_num) (denominator_mem_bounded_indices _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := exists_maximal_coordinate_minor s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, complex_coordinate_components, integral_field_realization_norm_of_coords, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [exists_integral_adjoint_separator, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := valuation_exponent_eq_of_agree s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (mem_generated_set_mono (by norm_num) (denominator_mem_bounded_indices _ s.ne i j n)))).1]
        refine derivative_order_drop_le_one s.ne ?_ h1 (f v complex_coordinate_components integral_field_realization_norm_of_coords) n0
        unfold valuation_pow_degree_le_of_total_degree_le at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg sum_109 (hY ⟨x, d⟩)).trans h_loc_11384).ge) m

end w_arith.LevelSeven_1
