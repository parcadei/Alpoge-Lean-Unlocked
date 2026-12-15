import P.ThetaCoefficientReindex_M93997
import P.EventuallyAndOfFieldExtensions_M32523
import P.EvalProductCoeffRelation_M79513

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open MvPolynomial NumberField NumberFieldEmbeddings_1
variable {g : ℕ}

lemma exists_homogenization_vanishing_at_infinity (P : MvPolynomial (Fin g) ℂ) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q.IsHomogeneous (P.totalDegree + 1) ∧
    (∀ y, y none = 1 → eval y Q = eval (fun l => y (some l)) P) ∧ ∀ y, y none = 0 → eval y Q = 0 := by
  refine ⟨(∑ k ∈ Finset.range (P.totalDegree + 1), X none ^ (P.totalDegree - k) * rename some (homogeneousComponent k P)) * X none,
    (IsHomogeneous.sum _ _ _ fun k hk => ?_).mul (isHomogeneous_X _ _), fun y h => ?_, fun y h => by simp [h]⟩
  · have := (isHomogeneous_X_pow (R := ℂ) (none : Option (Fin g)) (P.totalDegree - k)).mul
      ((homogeneousComponent_isHomogeneous k P).rename_isHomogeneous (f := some))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_mul, map_sum, map_pow, eval_X, h, one_pow, one_mul, mul_one, eval_rename]
    rfl
lemma factorial_divisibility_polynomial_criterion {N M D : ℕ} {α : Type} [Fintype α] {Ω : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : ComplexArithmetic.K.Adj_101 Ω) (hN : Even N) (M0 : M ≠ 0)
    (hM : N * (Fintype.card α * D).factorial ∣ M) (H : α → MvPolynomial (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) N) ℂ)
    (h : ∀ a, (∃ n ≤ D, (H a).IsHomogeneous n) ∧ ∃ p, eval (exi_109 N Ω p) (H a) ≠ 0) :
    ∃ l, ∀ a, eval (exi_109 N Ω (torsion_card_le_degree_pow M l)) (H a) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := arithmetic_height_condition_holds g N M _ 1 Ω (Finset.univ.image fun a => rename (Prod.mk 0) (H a)) h_mem_2487 hN M0 hM
    ((Finset.sum_le_card_nsmul _ _ D (Finset.forall_mem_image.2 fun a _ => let ⟨_, x, y⟩ := (h a).1
      (totalDegree_rename_le _ _).trans (y.totalDegree_le.trans x))).trans (Nat.mul_le_mul_right _ Finset.card_image_le))
    (Finset.forall_mem_image.2 fun a _ => by
      obtain ⟨⟨n, -, y⟩, p, hp⟩ := h a
      refine ⟨⟨fun _ => n, fun m hm => _root_.funext fun i => ?_⟩, fun _ => p, by rwa [eval_rename]⟩
      rw [← y.rename_isHomogeneous hm]
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.one_apply]
      exact Finset.sum_congr rfl fun v _ => by rw [Subsingleton.elim v.1 i, Pi.single_eq_same])
  exact ⟨l 0, fun a => by
    have := hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    rwa [eval_rename] at this⟩

def mono {ι : Type} (f : Option (Fin g) → ι) (d : ℕ) (b : ι) (m : Fin d → Option (Option (Fin g))) : MvPolynomial ι ℤ :=
  ∏ j, X ((m j).elim b f)
lemma pderiv_mono_eq_zero_of_not_mem {ι : Type} (f : Option (Fin g) → ι) (d : ℕ) (b : ι) : ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (mono f d b m) = 0 :=
  fun b' h1 h2 m => Finset.prod_induction _ (fun p => pderiv b' p = 0) (fun p q x y => by simp [x, y]) (by simp) fun j _ =>
    pderiv_X_of_ne (by
      rcases m j with _ | o
      exacts [h2.symm, fun c => h1 ⟨o, c⟩])
lemma matrix_of_diagonal_off_range {ι : Type} [Fintype ι] (f : Option (Fin g) → ι) (s : ι → ι → ℂ) (h1 : ∀ b ∉ Set.range f, s b b ≠ 0)
    (h2 : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → s b b' = 0) (W V : Option (Fin g) → ι → ℂ) (x1 : W none (f none) = 1)
    (du : ∀ l o, W (some l) (f o) = if o = some l then 1 else 0) (hW : ∀ o, ∀ b ∉ Set.range f, ∑ b', s b b' * W o b' = 0)
    (hV : ∀ o, ∀ b ∉ Set.range f, ∑ b', s b b' * V o b' = 0) : ∃ κ : ℂ, jacobian_minor_criterion V = κ • jacobian_minor_criterion W := by
  classical
  let G : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := .of fun j o => o.elim (V j (f none)) fun l =>
    V j (f (some l)) - V j (f none) * W none (f (some l))
  have r : ∀ j, ∀ b ∈ Set.range f, V j b - ∑ o, G j o * W o b = 0 := by
    rintro j _ ⟨_ | l, rfl⟩ <;> simp [G, du, x1]
  have a : ∀ j b, V j b - ∑ o, G j o * W o b = 0 := fun j b => by
    by_cases hb : b ∈ Set.range f
    · exact r j b hb
    have : ∑ b', s b b' * (V j b' - ∑ o, G j o * W o b') = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hV j b hb, Finset.mul_sum, mul_left_comm (s b _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun o => hW o b hb, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [Finset.sum_eq_single b (fun b' _ n => by
      by_cases c : b' ∈ Set.range f
      · rw [r j b' c, mul_zero]
      · rw [h2 b b' c n, zero_mul]) (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_left (h1 b hb)
  refine ⟨G.det, _root_.funext fun I => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, jacobian_minor_criterion, jacobian_minor_criterion, ← Matrix.det_mul]
  congr 1
  ext j i
  exact sub_eq_zero.1 (a j (I i))

lemma jacobian_minor_valuation_comparison (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a) : tangent_1 N Ω a = jacobian_minor_criterion fun o b => NumberFieldEmbeddings_1.valuation_comparison_of_linear_forms N Ω a b o := by
  ext I
  rw [tangent_1, jacobian_minor_criterion, ← Matrix.det_transpose]
  generalize NumberFieldEmbeddings_1.valuation_comparison_of_linear_forms N Ω a = A
  rfl
lemma jacobian_minor_comp_embedding {k ι : Type} [Field k] (i : k →+* ℂ) (W : Option (Fin g) → ι → k) : (jacobian_minor_criterion fun o b => i (W o b)) = i ∘ jacobian_minor_criterion W :=
  _root_.funext fun I => (i.map_det (Matrix.of fun j l => W j (I l))).symm

theorem normalized_log_height_bound_1 (hg : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (sum_range_mul_projector : height_bound_of_nonvanishing_witnesses) (g : ℕ) : SiegelGeometry.ThresholdIndexedPath fun M => ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Equ_100) [NumberField k]
    (z : AlgebraicPeriodData g M k), Height.logHeight z.y / Module.finrank ℚ k ≤ C * (field_height_constant k + Module.finrank ℚ k) := by
  classical
  obtain ⟨N', c', -, -, hN⟩ := exists_computable_polynomial_bounds
  obtain ⟨is_compatible_lie_extension, MatrixSpan, hI, hH⟩ := hN g
  obtain ⟨transfer_of_algebraic_independent_images, hE⟩ : ∃ transfer_of_algebraic_independent_images, arithmetic_system_condition transfer_of_algebraic_independent_images := ⟨_, arithmetic_system_of_density mv_polynomial_property_holds polynomial_specialization_condition_holds_9 arithmetic_height_condition_holds⟩
  generalize N' g = N at is_compatible_lie_extension MatrixSpan hI hH
  have ev : Even N := even_iff_two_dvd.2 (dvd_trans (by norm_num) MatrixSpan)
  choose n hn using fun (f : Option (Fin g) → ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) N) d => sum_range_mul_projector _ _ g f (mono f d) (transfer_of_algebraic_independent_images g N) (Nat.cast_nonneg _) (pderiv_mono_eq_zero_of_not_mem f d)
  obtain ⟨n₀, n0⟩ : ∃ n₀, ∀ f, ∀ d ≤ transfer_of_algebraic_independent_images g N, n f d ≤ n₀ := ⟨(Finset.univ ×ˢ Finset.range (transfer_of_algebraic_independent_images g N + 1)).sup fun p => n p.1 p.2,
    fun f d h => Finset.le_sup (f := fun p : _ × _ => n p.1 p.2) (b := (f, d))
      (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le h)⟩)⟩
  refine ⟨N * (Fintype.card (Option (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) N)) * (n₀ + 1 + transfer_of_algebraic_independent_images g N)).factorial,
    Nat.pos_of_ne_zero (mul_ne_zero is_compatible_lie_extension (Nat.factorial_ne_zero _)), fun M M0 hM =>
      ⟨(n₀ + 2) * (1 + c' g M), by positivity, fun k _ z => ?_⟩⟩
  have finite_pair_index_1 : N ∣ M := (dvd_mul_right _ _).trans hM
  obtain ⟨f, d, ρ, scaled_product_le, ind, hρ, hQ⟩ := hE g N M k z ev hI M0.ne' ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial
    ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))).trans hM)
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hh : Height.logHeight z.y / Module.finrank ℚ k * Module.finrank ℚ k = Height.logHeight z.y := div_mul_cancel₀ _ (by linarith)
  obtain ⟨t, t0, ht⟩ : ∃ t : k, t ≠ 0 ∧ ∀ b m, Height.logHeight₁ (ρ b m / t) ≤ Height.logHeight fun s : _ × _ => ρ s.1 s.2 := by
    by_cases c : ∀ b m, ρ b m = 0
    · exact ⟨1, one_ne_zero, fun b m => by rw [c, zero_div, Height.logHeight₁_zero]; exact Height.logHeight_nonneg _⟩
    push Not at c
    obtain ⟨b₀, m₀, c⟩ := c
    exact ⟨_, c, fun b m => (hg k k _ fun s : _ × _ => ρ s.1 s.2).2.1 (b, m) (b₀, m₀)⟩
  refine (hn f d k (fun b m => ρ b m / t) _ (c' g M) (Nat.cast_nonneg _) (fun b m => (ht b m).trans (hρ.trans_eq (by
    rw [mul_assoc, add_mul, hh, one_mul]))) fun P P0 bounded_bilinear_relation_complexity => ?_).trans ?_
  swap
  · have analytic_at_of_local_condition := field_height_constant_nonneg_1 k
    have c0 : (0 : ℝ) ≤ c' g M := Nat.cast_nonneg _
    rw [mul_assoc]
    exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right (n0 f d scaled_product_le) 2) (by nlinarith) (by positivity) (by positivity)
  obtain ⟨Q, complex_auxiliary_function_1⟩ : ∃ Q : _ → MvPolynomial (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) N) ℂ, ∀ b, Q b = ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f) :=
    ⟨_, fun _ => rfl⟩
  simp only [← complex_auxiliary_function_1] at hQ
  have hom : ∀ b, (Q b).IsHomogeneous d := fun b => complex_auxiliary_function_1 b ▸ IsHomogeneous.sum _ _ _ fun m _ => by
    simpa using (IsHomogeneous.prod Finset.univ (fun j => (X ((m j).elim b f) : MvPolynomial _ ℂ)) (fun _ => 1)
      fun j _ => isHomogeneous_X _ _).C_mul _
  have h_loc_6183 : ∀ b, Q b = ∑ m, C (z.i (ρ b m)) * map (algebraMap ℤ ℂ) (mono f d b m) := fun b => by simp [complex_auxiliary_function_1, mono]
  have it : z.i t ≠ 0 := (map_ne_zero _).2 t0
  have eval_product_coeff_relation : ∀ (ν : _ → MvPolynomial (ComplexArithmetic.K.FiniteRelationWitnesses (Fin g) N) ℤ) b (x : _ → k), eval (z.i ∘ x) (∑ m, C (z.i (ρ b m)) *
      map (algebraMap ℤ ℂ) (ν m)) = z.i t * z.i (alg_hom_eq_of_separable_pow ν (fun m => ρ b m / t) x) := fun ν b x => by
    rw [map_eval_nested_polynomial_2, alg_hom_eq_of_separable_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, eval_C, eval_map, map_div₀, ← mul_assoc, mul_div_cancel₀ _ it]; rfl
  obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := exists_homogenization_vanishing_at_infinity (map z.i P)
  obtain ⟨l, hl⟩ := factorial_divisibility_polynomial_criterion z.exi_130 ev M0.ne' hM (fun o => o.elim (rename f R) fun b => if b ∈ Set.range f then 1 else pderiv b (Q b)) (by
    rintro (_ | b)
    · refine ⟨⟨_, (Nat.succ_le_succ ((total_degree_map_le_2 _ _).trans
        (bounded_bilinear_relation_complexity.trans (n0 f d scaled_product_le)))).trans (Nat.le_add_right _ _), r1.rename_isHomogeneous⟩, ?_⟩
      by_contra! c
      refine P0 (map_injective z.i z.i.injective ((MvPolynomial.funext fun y => ?_).trans (map_zero _).symm))
      have := r2 (fun o => o.elim 1 y) rfl
      rw [ind R _ r1 fun a => (eval_rename _ _ _).symm.trans (c a)] at this
      exact this.symm
    · simp only [Option.elim]
      split_ifs with c
      · exact ⟨⟨0, Nat.zero_le _, isHomogeneous_one _ _⟩, 0, by simp⟩
      · exact ⟨⟨_, by omega, (hom b).pderiv⟩, (hQ b c).2⟩)
  obtain ⟨x', ⟨κ', com_109, e'⟩, hx'⟩ := polynomial_specialization_condition_holds_9 g N M k z M0.ne' finite_pair_index_1 l
  have local_pair_relation : eval (exi_109 N z.Ω (torsion_card_le_degree_pow M l) ∘ f) R ≠ 0 := by rw [← eval_rename]; exact hl none
  have x0 : x' (f none) ≠ 0 := fun c => local_pair_relation (add_le_mul_add_div _ (by simp [e', c]))
  obtain ⟨x, κ, x1, com_109, e, hx⟩ : ∃ (x : _ → k) (κ : ℂ), x (f none) = 1 ∧ κ ≠ 0 ∧ exi_109 N z.Ω (torsion_card_le_degree_pow M l) = κ • (z.i ∘ x) ∧
      Height.logHeight x ≤ Height.logHeight z.y := ⟨(x' (f none))⁻¹ • x', κ' * z.i (x' (f none)), by simp [x0],
    mul_ne_zero com_109 ((map_ne_zero _).2 x0), by rw [e']; ext b; simp [x0, mul_assoc],
    by rwa [Height.logHeight_smul_eq_logHeight _ (inv_ne_zero x0)]⟩
  have pd : ∀ b b', eval (exi_109 N z.Ω (torsion_card_le_degree_pow M l)) (pderiv b' (Q b)) =
      κ ^ (d - 1) * z.i t * z.i (alg_hom_eq_of_separable_pow (fun m => pderiv b' (mono f d b m)) (fun m => ρ b m / t) x) := fun b b' => by
    rw [e, homogeneous_ideal_vanishes_smul (hom b).pderiv, mul_assoc, ← eval_product_coeff_relation, h_loc_6183]
    simp only [map_sum, pderiv_C_mul, pderiv_map]
  have s0 : ∀ b ∉ Set.range f, alg_hom_eq_of_separable_pow (fun m => pderiv b (mono f d b m)) (fun m => ρ b m / t) x ≠ 0 := fun b hb c => by
    have := hl (some b)
    simp only [Option.elim, if_neg hb, pd, c, map_zero, mul_zero] at this
    exact this rfl
  refine ⟨x, ⟨x1, fun b hb => ⟨?_, s0 b hb⟩, hh.symm ▸ hx, fun W wei_121 tez_100 twm_100 => ?_⟩, fun c => local_pair_relation ?_⟩
  · have := (hQ b hb).1 (torsion_card_le_degree_pow M l)
    rw [e, homogeneous_ideal_vanishes_smul (hom b), h_loc_6183, eval_product_coeff_relation] at this
    simpa [com_109, t0] using this
  · have ker : ∀ o, ∀ b ∉ Set.range f, ∑ b', z.i (alg_hom_eq_of_separable_pow (fun m => pderiv b' (mono f d b m)) (fun m => ρ b m / t) x) *
        NumberFieldEmbeddings_1.valuation_comparison_of_linear_forms N z.Ω (torsion_card_le_degree_pow M l) b' o = 0 := fun o b hb => by
      have := mv_polynomial_property_holds g N d z.Ω _ z.exi_130 (hom b) (hQ b hb).1 (torsion_card_le_degree_pow M l) o
      simp only [pd, mul_assoc, ← Finset.mul_sum] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ com_109))).resolve_left it
    obtain ⟨u, hu⟩ := matrix_of_diagonal_off_range f (fun b b' => z.i (alg_hom_eq_of_separable_pow (fun m => pderiv b' (mono f d b m)) (fun m => ρ b m / t) x))
      (fun b hb => (map_ne_zero z.i).2 (s0 b hb)) (fun b b' h1 h2 => by
      simp [alg_hom_eq_of_separable_pow, pderiv_mono_eq_zero_of_not_mem f d b b' h1 h2]) (fun o b => z.i (W o b)) (fun o b => NumberFieldEmbeddings_1.valuation_comparison_of_linear_forms N z.Ω (torsion_card_le_degree_pow M l) b o)
      (by simp only [wei_121, x1, map_one]) (fun l o => by simp only [tez_100]; split_ifs <;> simp) (by
      rintro (_ | l') b hb
      · have := ker none b hb
        simp only [show ∀ b', NumberFieldEmbeddings_1.valuation_comparison_of_linear_forms N z.Ω (torsion_card_le_degree_pow M l) b' none = κ * z.i (x b') from congrFun e, mul_left_comm _ κ,
          ← Finset.mul_sum] at this
        simp only [wei_121]
        exact (mul_eq_zero.1 this).resolve_left com_109
      · simpa only [map_sum, map_mul, map_zero] using congrArg z.i (twm_100 l' b hb)) ker
    have tg : tangent_1 N z.Ω (torsion_card_le_degree_pow M l) = u • (z.i ∘ jacobian_minor_criterion W) := by
      rw [jacobian_minor_valuation_comparison, hu, jacobian_minor_comp_embedding]
    have ne := hI z.Ω z.exi_130 (torsion_card_le_degree_pow M l)
    have := hH M M0.ne' finite_pair_index_1 k z l (jacobian_minor_criterion W) ⟨u, fun c => ne (by rw [tg, c, zero_smul]), tg⟩
    refine ⟨fun c => ne (by rw [tg, c]; ext; simp), ?_⟩
    rw [sub_mul, mul_assoc, hh]; linarith
  · rw [e, show (κ • (z.i ∘ x)) ∘ f = κ • fun o => z.i (x (f o)) from rfl, homogeneous_ideal_vanishes_smul r1, r2 _ (by rw [x1, map_one]), eval_map,
      show eval₂ z.i (fun l => z.i (x (f (some l)))) P = z.i (eval (fun l => x (f (some l))) P) from (eval₂_comp _ _ _).symm,
      c, map_zero, mul_zero]

open SiegelGeometry SiegelGeometry.SchemeSetting_1 w_arith.AbelianHeights_1 Complex in
theorem root_element_polynomial_bound (h0 : integral_differential_tensor_lattice) (hg : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (sum_range_mul_projector : height_bound_of_nonvanishing_witnesses) : trace_bound_ideal_norm_condition := fun g => ThresholdIndexedPath.mono (normalized_log_height_bound_1 hg sum_range_mul_projector g) fun M hM ⟨C, C0, h⟩ => by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨Fintype.card (FiniteRelationWitnesses g M) ^ 2 * C, fun τ hτ k _ Y hζ hY => ?_⟩
  have analytic_at_of_local_condition := field_height_constant_nonneg_1 k
  by_cases n0 : number_field_evaluation_estimate M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : number_field_evaluation_estimate M τ c₀ ≠ 0 := hc₀
  let y : FiniteRelationWitnesses g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => theta_coefficient_reindex (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← ex_zpow]
    refine Eq.trans ?_ (quadratic_exp_invariant_int_shift 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (exi_103.symm c) / ζ ^ n (exi_103.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ComplexArithmetic.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, number_field_evaluation_estimate M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := exi_103.surjective c
      have h1 : algebraMap k ℂ (y i) = number_field_evaluation_estimate M τ i / number_field_evaluation_estimate M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := ex_pow_succ_ne_zero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : Der_100 g M => y (exi_103.symm c) / ζ ^ n (exi_103.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (exi_103 (g := g) (M := M)).symm y]
    refine NumberFieldEmbeddings_1.log_height_congr_abs fun v c => ?_
    have wed_100 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, wed_100, one_pow, div_one]
    rfl
  have e : complex_vector_height (number_field_evaluation_estimate M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb
end is_admissible_matrix.galois_equivariant_correspondence_growth
