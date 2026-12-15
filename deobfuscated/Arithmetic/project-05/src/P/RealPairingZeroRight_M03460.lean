import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import P.RealPairingSmulLeft_M65588

section

open ExplicitBounds_1.AnalyticDifferentials_1
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix Topology

theorem four_term_identity_on_dense_open {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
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

theorem dense_ne_zero_of_differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ hf.differentiableOn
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

omit [DecidableEq n] in
theorem real_pairing_add_left_1 (a b c : period_coordinate_space n) :
    real_pairing (a + b) c = real_pairing a c + real_pairing b c := by
  simp only [real_pairing, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem real_pairing_add_right (a b c : period_coordinate_space n) :
    real_pairing a (b + c) = real_pairing a b + real_pairing a c := by
  simp only [real_pairing, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem real_pairing_smul_left (r : ℝ) (a b : period_coordinate_space n) :
    real_pairing (r • a) b = r * real_pairing a b := by
  simp only [real_pairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem real_pairing_smul_right_1 (r : ℝ) (a b : period_coordinate_space n) :
    real_pairing a (r • b) = r * real_pairing a b := by
  simp only [real_pairing, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem real_pairing_skew_1 (a b : period_coordinate_space n) :
    real_pairing a b = - real_pairing b a := by
  simp only [real_pairing]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem real_pairing_zero_right (a : period_coordinate_space n) : real_pairing a 0 = 0 := by simp [real_pairing]

theorem neg_one_zpow_mul_self_1 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem theta_period_translation_2 (h : is_period_matrix Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : period_coordinate_space n) :
    theta_value_1 Ω (y + period_lattice_vector l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complex_phase
      (-(real_pairing (period_lattice_vector l) y : ℝ)) * theta_value_1 Ω y := by
  have := congrFun (h.theta_parity_transformation l) y
  simp only [stable_of_integral_pairing, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← complex_phase_add]
  simp [complex_phase_zero]

theorem theta_fourfold_product (h : is_period_matrix Ω) {a b c d : period_coordinate_space n}
    (hs : a + b + c + d = 0) :
    period_transformation_law Ω 1 fun x => theta_value_1 Ω ((1 / 2 : ℝ) • x + a) * theta_value_1 Ω
      ((1 / 2 : ℝ) • x + b) *
      theta_value_1 Ω ((1 / 2 : ℝ) • x + c) * theta_value_1 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.exists_period_linear_equiv
  have := period_transformation_law.witt_filtration_finset_prod (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => stable_of_integral_pairing 1 (![a, b, c, d] i) (theta_value_1 Ω)) (fun i =>
      h.period_matrix_level_one.stable_of_integral_pairing h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, real_pairing_smul_left,
        real_pairing_smul_right_1, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, stable_of_integral_pairing, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : complex_phase (real_pairing a y) * complex_phase (real_pairing b y) * complex_phase
    (real_pairing c y) * complex_phase (real_pairing d y) = 1 := by
    rw [← complex_phase_add, ← complex_phase_add, ← complex_phase_add, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← real_pairing_add_left_1, ← real_pairing_add_left_1, ← real_pairing_add_left_1, hs, real_pairing_skew_1,
      real_pairing_zero_right]
    simp [complex_phase_zero]
  linear_combination (-(theta_value_1 Ω (y + a) * theta_value_1 Ω (y + b) * theta_value_1 Ω
    (y + c) * theta_value_1 Ω (y + d))) * e

theorem theta_product_identity (h : is_period_matrix Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : period_coordinate_space n} (hs : a + b + c + d = 0) :
    ∃ e : paired_residue_indices n m → ℂ, ∀ x : period_coordinate_space n, ∑ i, e i * theta_period_value m Ω x i =
      theta_value_1 Ω ((m / 2 : ℝ) • x + a) * theta_value_1 Ω ((m / 2 : ℝ) • x + b) *
      theta_value_1 Ω ((m / 2 : ℝ) • x + c) * theta_value_1 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.exists_theta_expansion hm h0 (theta_fourfold_product h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • period_lattice_vector l) =
        (1 / 2 : ℝ) • x + period_lattice_vector ((k : ℤ) • l) := by
      ext i <;> simp [period_lattice_vector] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • period_lattice_vector l = (2 : ℝ) • period_lattice_vector ((k : ℤ) • l) := by
      ext i <;> simp [period_lattice_vector] <;> ring
    simp only [stable_of_integral_pairing, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have spe_100 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at spe_100
    subst spe_100
    simp only [add_right_comm y (period_lattice_vector l'), theta_period_translation_2 h]
    have s := neg_one_zpow_mul_self_1 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : complex_phase ((1 : ℝ) * real_pairing ((2 : ℝ) • period_lattice_vector l') ((2 : ℝ) • y)) * complex_phase
      (-(real_pairing (period_lattice_vector l') (y + a) : ℝ)) *
        complex_phase (-(real_pairing (period_lattice_vector l') (y + b) : ℝ)) * complex_phase
          (-(real_pairing (period_lattice_vector l') (y + c) : ℝ)) *
        complex_phase (-(real_pairing (period_lattice_vector l') (y + d) : ℝ)) = 1 := by
      have z : real_pairing (period_lattice_vector l') a + real_pairing
        (period_lattice_vector l') b + real_pairing (period_lattice_vector l') c + real_pairing
        (period_lattice_vector l') d = 0 := by
        rw [← real_pairing_add_right, ← real_pairing_add_right, ← real_pairing_add_right, hs,
          real_pairing_zero_right]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← complex_phase_add, ← complex_phase_add, ← complex_phase_add, ← complex_phase_add, ← complex_phase_zero]
      congr 1
      simp only [real_pairing_add_right, real_pairing_smul_left, real_pairing_smul_right_1]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (theta_value_1 Ω (y + a) * theta_value_1 Ω (y + b) * theta_value_1 Ω
      (y + c) * theta_value_1 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end ExplicitBounds_1.ArithmeticLinearAlgebra

end

section

open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : rational_alg_closure →+* ℂ}

open Matrix in
theorem even_period_transformation_comparison {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : period_coordinate_space n → ℂ} (h : is_period_matrix Ω) (h' : is_period_matrix Ω') (hm : Even m)
      (hF : period_transformation_law Ω 1 F) (hF' : period_transformation_law Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) F = F) (hl' : ∀ l,
      stable_of_integral_pairing 1 ((m : ℝ) • period_lattice_vector l) F' = F')
    (T : period_coordinate_space n →ₗ[ℝ] period_coordinate_space n) (Λ : AddSubgroup (period_coordinate_space n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (period_lattice_vector l) = period_lattice_vector (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (period_lattice_vector l) = (m : ℝ) • period_lattice_vector l' → ∃ l'',
      period_lattice_vector l = (m : ℝ) • period_lattice_vector l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (complex_phase (real_pairing a b)) = complex_phase (real_pairing (T a) (T b)))
    (h₅ : ∀ l, period_lattice_vector l ∈ Λ) (h₆ : ∀ b : paired_residue_indices n m, residue_period_coordinates b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (theta_value_1 Ω a) = d * theta_value_1 Ω' (T a) := by
  have k : (Fintype.card (paired_residue_indices n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_residue_action (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := period_function_eq_smul_theta h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := smul_residue_coordinates_mem_lattice b
  have hu' : (m : ℝ) • T (residue_period_coordinates b) = period_lattice_vector (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := torsion_period_lattice_condition h' hm hF' hl' hu'
  choose r hr using fun c : paired_residue_indices n m => exists_laurent_congruence (m := m)
    (integer_series_to_laurent c + (2 : ℤ) • U (integer_series_to_laurent c))
  choose w hw using fun c => hr c 0
  simp only [show integer_series_to_laurent (0 : paired_residue_indices n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (integer_series_to_laurent c + (-1 : ℤ) • integer_series_to_laurent c') (w c + (-1 : ℤ) • w c') (by
      rw [period_lattice_vector_add, period_lattice_vector_zsmul, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [period_lattice_vector_add, period_lattice_vector_zsmul]
      push_cast
      module)
    rw [← Int.cast_natCast, ← period_lattice_vector_zsmul] at hl
    exact residue_representative_unique_1 (l := l) (by rw [← period_lattice_vector_injective hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (theta_value_1 Ω a) = c * c₁ * theta_value_1 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - residue_period_coordinates b))
    have e' := congrFun hc' (T (a - residue_period_coordinates b))
    rw [period_function_action, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => complex_phase (-2 * real_pairing (T (residue_period_coordinates b))
        (period_lattice_vector (integer_series_to_laurent c))) • period_translate (integer_series_to_laurent c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (lattice_phase_add_multiple hm hl' hu' (integer_series_to_laurent (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [residue_action_on_period_function, period_translate, stable_of_integral_pairing, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (complex_phase_ne_zero (real_pairing (T (residue_period_coordinates b))
      (T (a - residue_period_coordinates b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (integer_series_to_laurent l))
    rw [map_neg, map_add, real_pairing_neg_left, real_pairing_neg_left, real_pairing_add_left,
      real_pairing_add_left, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), complex_phase_eq_neg_one_pow,
      map_zpow₀, map_neg,
      map_one, ← complex_phase_eq_neg_one_pow,
        complex_phase_eq_of_even_shift_1 (s := ((integer_series_to_laurent l + (2 : ℤ) • U (integer_series_to_laurent l)).1 ⬝ᵥ
        (integer_series_to_laurent l + (2 : ℤ) • U (integer_series_to_laurent l)).2 :
          ℤ)) (t := ((integer_series_to_laurent l).1 ⬝ᵥ (integer_series_to_laurent l).2 : ℤ))
        ((integer_series_to_laurent l).1 ⬝ᵥ (U (integer_series_to_laurent l)).2 + (U (integer_series_to_laurent l)).1 ⬝ᵥ
          (integer_series_to_laurent l).2 + 2 * ((U (integer_series_to_laurent l)).1 ⬝ᵥ (U (integer_series_to_laurent l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end ExplicitBounds_1.ArithmeticLinearAlgebra

end
