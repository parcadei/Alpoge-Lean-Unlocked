import P.DistLeOfRareResidueError_M44587

namespace ComplexArithmetic.K

open Complex Matrix Topology

theorem four_term_relation_extension {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have def_101 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have ist_100 : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have ist_101 : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have ite_101 : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := ist_101 (x + y) x a (by simpa using b)
    have q := ist_101 (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have ite_102 : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, unit_equation_ratio_height_le⟩, four_tuple_coordinates⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (def_101 0)).inter_of_isOpen_right (d2 t) (ist_100 t)).nonempty
    have a := ite_101 _ _ map_zeta_ratio_inv_action determinant_product_equations_of_fintype
    have b := ite_101 _ _ unit_equation_ratio_height_le four_tuple_coordinates
    have c := ite_101 _ _ map_zeta_ratio_inv_action unit_equation_ratio_height_le
    have d := ite_101 _ _ determinant_product_equations_of_fintype four_tuple_coordinates
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, ite_102, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, ite_102, ite_101 _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem dense_nonzero_of_differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analytic_on_nhd_of_differentiable_on_1 isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

theorem ex_add_1 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem ex_ne_zero_1 (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem ex_zero_1 : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem sym_add_left (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem sym_add_right (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem sym_smul_left_1 (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_smul_right_1 (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_skew_1 (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem sym_zero_1 (a : V n) : sym a 0 = 0 := by simp [sym]

theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem automorphic_norm_formula (h : Adj_101 Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    EvenAutomorphicFunctionConditions Ω (y + exists_kernel_vector_or_bounded_multiplier l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (exists_kernel_vector_or_bounded_multiplier l) y : ℝ)) * EvenAutomorphicFunctionConditions Ω y := by
  have := congrFun (h.lattice_action_eq_sign_smul l) y
  simp only [trdeg_of_independent_coordinate_polynomials, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← ex_add_1]
  simp [ex_zero_1]

theorem automorphic_product_half (h : Adj_101 Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    DifferentiablePointGerm Ω 1 fun x => EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x + a) * EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x + b) *
      EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x + c) * EvenAutomorphicFunctionConditions Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  have := DifferentiablePointGerm.witt_filtration_finset_prod (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => trdeg_of_independent_coordinate_polynomials 1 (![a, b, c, d] i) (EvenAutomorphicFunctionConditions Ω)) (fun i => h.integral_of_derivation_valuation_bounds.trdeg_of_independent_coordinate_polynomials h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, sym_smul_left_1,
        sym_smul_right_1, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, trdeg_of_independent_coordinate_polynomials, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← ex_add_1, ← ex_add_1, ← ex_add_1, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_left, ← sym_add_left, ← sym_add_left, hs, sym_skew_1,
      sym_zero_1]
    simp [ex_zero_1]
  linear_combination (-(EvenAutomorphicFunctionConditions Ω (y + a) * EvenAutomorphicFunctionConditions Ω (y + b) * EvenAutomorphicFunctionConditions Ω (y + c) * EvenAutomorphicFunctionConditions Ω (y + d))) * e

theorem automorphic_product_scaled (h : Adj_101 Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : FiniteRelationWitnesses n m → ℂ, ∀ x : V n, ∑ i, e i * exi_110 m Ω x i =
      EvenAutomorphicFunctionConditions Ω ((m / 2 : ℝ) • x + a) * EvenAutomorphicFunctionConditions Ω ((m / 2 : ℝ) • x + b) *
      EvenAutomorphicFunctionConditions Ω ((m / 2 : ℝ) • x + c) * EvenAutomorphicFunctionConditions Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.is_unit_of_specialized_block_matrix hm h0 (automorphic_product_half h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l) =
        (1 / 2 : ℝ) • x + exists_kernel_vector_or_bounded_multiplier ((k : ℤ) • l) := by
      ext i <;> simp [exists_kernel_vector_or_bounded_multiplier] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l = (2 : ℝ) • exists_kernel_vector_or_bounded_multiplier ((k : ℤ) • l) := by
      ext i <;> simp [exists_kernel_vector_or_bounded_multiplier] <;> ring
    simp only [trdeg_of_independent_coordinate_polynomials, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have spe_100 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at spe_100
    subst spe_100
    simp only [add_right_comm y (exists_kernel_vector_or_bounded_multiplier l'), automorphic_norm_formula h]
    have s := neg_one_zpow_mul_self (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • exists_kernel_vector_or_bounded_multiplier l') ((2 : ℝ) • y)) * ex (-(sym (exists_kernel_vector_or_bounded_multiplier l') (y + a) : ℝ)) *
        ex (-(sym (exists_kernel_vector_or_bounded_multiplier l') (y + b) : ℝ)) * ex (-(sym (exists_kernel_vector_or_bounded_multiplier l') (y + c) : ℝ)) *
        ex (-(sym (exists_kernel_vector_or_bounded_multiplier l') (y + d) : ℝ)) = 1 := by
      have z : sym (exists_kernel_vector_or_bounded_multiplier l') a + sym (exists_kernel_vector_or_bounded_multiplier l') b + sym (exists_kernel_vector_or_bounded_multiplier l') c + sym (exists_kernel_vector_or_bounded_multiplier l') d = 0 := by
        rw [← sym_add_right, ← sym_add_right, ← sym_add_right, hs, sym_zero_1]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← ex_add_1, ← ex_add_1, ← ex_add_1, ← ex_add_1, ← ex_zero_1]
      congr 1
      simp only [sym_add_right, sym_smul_left_1, sym_smul_right_1]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (EvenAutomorphicFunctionConditions Ω (y + a) * EvenAutomorphicFunctionConditions Ω (y + b) * EvenAutomorphicFunctionConditions Ω (y + c) * EvenAutomorphicFunctionConditions Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end ComplexArithmetic.K
