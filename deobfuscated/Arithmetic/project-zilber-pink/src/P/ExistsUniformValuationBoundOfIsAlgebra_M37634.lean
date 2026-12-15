import P.FormalPointLift_M42851
import P.PolynomialExpressionBoundMapOfMonomial_M39928
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.analytic_slice_decomposition
open Matrix Filter MvPowerSeries
open W (BoundedAlgebraicInteger)
open W.IntegralLinearIndependence (mono exists_bounded_local_ideal_expansion tendsto_of_flat_valuation_transfer mul root_weight_of_positive_form witt_filtration_finset_prod polynomial_expression_bound_map_of_monomials integral_linear_independence exists_independent_subfamily_span_eq)

variable {B B' : ℝ} {x y : ℂ}

theorem bounded_algebraic_integer_add (h : BoundedAlgebraicInteger B x) (h' : BoundedAlgebraicInteger B y) : BoundedAlgebraicInteger (B + 1) (x + y) := ⟨h.1.add h'.1, fun σ => by
  rw [map_add, Real.exp_add]
  nlinarith [norm_add_le (σ x) (σ y), h.2 σ, h'.2 σ, Real.add_one_le_exp 1, Real.exp_pos B]⟩
theorem algebra_bound_mono (h : tangent_size B x) (e : B ≤ B') : tangent_size B' x := let ⟨d, a, b, c⟩ := h; ⟨d, a, mono b e, mono c e⟩
theorem tangent_size_of_bounded_integer (h : BoundedAlgebraicInteger B x) (e : 0 ≤ B) : tangent_size B x := ⟨1, one_ne_zero, mono tendsto_of_flat_valuation_transfer e, by rwa [one_mul]⟩
theorem mul_bound_of_integral_bounds (h : tangent_size B x) (h' : tangent_size B' y) : tangent_size (B + B') (x * y) :=
  let ⟨d, a, b, c⟩ := h
  let ⟨d', a', b', c'⟩ := h'
  ⟨d * d', mul_ne_zero a a', mul b b', mul_mul_mul_comm d x d' y ▸ mul c c'⟩
theorem quadratic_add_rat_smul (h : tangent_size B x) (h' : tangent_size B' y) : tangent_size (B + B' + 1) (x + y) :=
  let ⟨d, a, b, c⟩ := h
  let ⟨d', a', b', c'⟩ := h'
  ⟨d * d', mul_ne_zero a a', mono (mul b b') (by linarith), by convert bounded_algebraic_integer_add (mul c b') (mul b c') using 1; ring⟩
theorem matrix_product_eq_neg_reverse (h : tangent_size B x) : tangent_size B (-x) := let ⟨d, a, b, c⟩ := h; ⟨d, a, b, by simpa using root_weight_of_positive_form c 1⟩
theorem representation_inv_mul (h : tangent_size B x) : tangent_size B x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | x0
  · rwa [_root_.inv_zero]
  · obtain ⟨d, a, b, c⟩ := h
    exact ⟨d * x, mul_ne_zero a x0, c, by rwa [mul_inv_cancel_right₀ x0]⟩
theorem den {κ : Type} [Fintype κ] (a : κ → ℂ) (h : ∀ j, tangent_size B (a j)) : ∃ d, d ≠ 0 ∧ ∀ j, BoundedAlgebraicInteger (Fintype.card κ * B) (d * a j) := by
  classical
  choose d d0 h1 h2 using h
  refine ⟨∏ j, d j, Finset.prod_ne_zero_iff.2 fun j _ => d0 j, fun j => ?_⟩
  have := witt_filtration_finset_prod Finset.univ (fun l => d l * if l = j then a j else 1) (fun _ => B) fun l _ => by
    split_ifs with e
    · exact e ▸ h2 l
    · rw [mul_one]; exact h1 l
  rwa [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ j), Finset.sum_const, nsmul_eq_mul] at this

theorem root_size_le_coeff_bound_add_one {Q : Polynomial ℂ} (entry_condition : Q ≠ 0) (h : ∀ i, BoundedAlgebraicInteger B (Q.coeff i)) (r : Q.IsRoot x) : tangent_size (B + 1) x := by
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 entry_condition, mono (h _) (by linarith), ?_, fun σ => ?_⟩
  · obtain ⟨P, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap (integralClosure ℤ ℂ) ℂ) Q).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (h i).1⟩, rfl⟩)
    rw [Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    exact isIntegral_trans _ (isIntegral_leadingCoeff_smul P x (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]))
  · have a := (r.map (f := σ.toRingHom)).norm_lt_cauchyBound (Polynomial.map_ne_zero entry_condition)
    have b : (Finset.range (Q.map σ.toRingHom).natDegree).sup (‖(Q.map σ.toRingHom).coeff ·‖₊) ≤ ⟨_, (Real.exp_pos B).le⟩ :=
      Finset.sup_le fun i _ => by rw [Polynomial.coeff_map]; exact (h i).2 σ
    rw [Polynomial.cauchyBound, Polynomial.leadingCoeff_map] at a
    have c : ‖σ x‖ ≤ Real.exp B / ‖σ Q.leadingCoeff‖ + 1 :=
      NNReal.coe_le_coe.2 (a.le.trans (add_le_add (div_le_div_of_nonneg_right b zero_le) le_rfl))
    have d : 0 < ‖σ Q.leadingCoeff‖ := norm_pos_iff.2 ((_root_.map_ne_zero σ).2 (Polynomial.leadingCoeff_ne_zero.2 entry_condition))
    have e : ‖σ Q.leadingCoeff‖ ≤ _ := (h _).2 σ
    replace c := mul_le_mul_of_nonneg_left c d.le
    rw [mul_add, mul_div_cancel₀ _ d.ne'] at c
    rw [map_mul, norm_mul, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1, Real.exp_pos B]
theorem coordinate_derivative_of_simple_root {P : Polynomial ℂ} {n : ℕ} (P0 : P ≠ 0) (hn : P.natDegree < n) (h : ∀ i : Fin n, tangent_size B (P.coeff i)) (r : P.IsRoot x) :
    tangent_size (n * B + 1) x := by
  obtain ⟨d, d0, hd⟩ := den _ h
  rw [Fintype.card_fin] at hd
  refine root_size_le_coeff_bound_add_one (Q := .C d * P) (mul_ne_zero (Polynomial.C_ne_zero.2 d0) P0) (fun i => ?_) (r.dvd (dvd_mul_left _ _))
  rw [Polynomial.coeff_C_mul]
  by_cases e : i < n
  · exact hd ⟨i, e⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact exists_bounded_local_ideal_expansion

theorem proj (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, tangent_size B (M i j)) → (∀ i j, tangent_size B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, BoundedAlgebraicInteger (K * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  set r := Fintype.card ρ with hr
  refine ⟨r + (r * (Fintype.card (ρ × β) + r) + Fintype.card (ρ × α)), fun B M M' vector_submodule_of_matrix h h' => ?_⟩
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', h_loc_19278, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := integral_linear_independence β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, h_loc_19278, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, BoundedAlgebraicInteger (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v wed_100 => by
    induction wed_100 using Submodule.span_induction with
    | mem v wed_100 => exact h v wed_100
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => exists_bounded_local_ideal_expansion⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, wed_100, e⟩ := row i
    have := polynomial_expression_bound_map_of_monomials (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (wed_100.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left vector_submodule_of_matrix tendsto_inv_pow_at_top_zero, mul_le_mul_of_nonneg_left vector_submodule_of_matrix (mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)]
  · obtain ⟨v, wed_100, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, wed_100.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, h_loc_3617, h_mem_2215⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine h_loc_3617 (sp S _ (fun v wed_100 => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, wed_100, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact h_mem_2215.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)

theorem exists_uniform_valuation_bound_of_is_algebraic {X : ℝ} (h : 2 ≤ X) (K c : ℕ) : K * X ^ c + 1 ≤ X ^ (c + K) := by
  have a : 1 ≤ X ^ c := one_le_pow₀ (by linarith)
  have b : (K : ℝ) + 1 ≤ X ^ K := le_trans (by exact_mod_cast Nat.succ_le_of_lt K.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two h K)
  rw [pow_add]; nlinarith

variable {ι σ : Type} {X : ι → ℝ} (hX : ∀ i, 2 ≤ X i)
include hX
theorem up {c c' : ℕ} (e : c ≤ c') {i} (h : tangent_size (X i ^ c) x) : tangent_size (X i ^ c') x :=
  algebra_bound_mono h (pow_le_pow_right₀ (by linarith [hX i]) e)
def OrthogonalTripotentDecomposition : Subring (ι → ℂ) where
  carrier := {z | ∃ c : ℕ, ∀ i, tangent_size (X i ^ c) (z i)}
  zero_mem' := ⟨0, fun _ => tangent_size_of_bounded_integer exists_bounded_local_ideal_expansion (by simp)⟩
  one_mem' := ⟨0, fun _ => tangent_size_of_bounded_integer (mono tendsto_of_flat_valuation_transfer (by simp)) (by simp)⟩
  neg_mem' := fun ⟨c, h⟩ => ⟨c, fun i => matrix_product_eq_neg_reverse (h i)⟩
  add_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c' + 2, fun i => algebra_bound_mono (quadratic_add_rat_smul (up hX (Nat.le_add_right c c') (h i))
    (up hX (Nat.le_add_left c' c) (h' i))) (by have := exists_uniform_valuation_bound_of_is_algebraic (hX i) 2 (c + c'); push_cast at this; linarith)⟩
  mul_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c' + 2, fun i => algebra_bound_mono (mul_bound_of_integral_bounds (up hX (Nat.le_add_right c c') (h i))
    (up hX (Nat.le_add_left c' c) (h' i))) (by have := exists_uniform_valuation_bound_of_is_algebraic (hX i) 2 (c + c'); push_cast at this; linarith)⟩
theorem inv_mem_tripotent_decomposition {z : ι → ℂ} (h : z ∈ OrthogonalTripotentDecomposition hX) : z⁻¹ ∈ OrthogonalTripotentDecomposition hX := h.imp fun _ h i => representation_inv_mul (h i)
theorem eventually_norm_sub_fderiv_le_second_variable {κ : Type} [Finite κ] (z : κ → ι → ℂ) (h : ∀ k, z k ∈ OrthogonalTripotentDecomposition hX) : ∃ c : ℕ, ∀ k i, tangent_size (X i ^ c) (z k i) := by
  choose c hc using h
  obtain ⟨b, hb⟩ := Finite.exists_le c
  exact ⟨b, fun k i => up hX (hb k) (hc k i)⟩
theorem exists_uniform_power_bound_for_roots {S : Type} [CommRing S] (u : ι → S →+* ℂ) (hu : ∀ s, (fun i => u i s) ∈ OrthogonalTripotentDecomposition hX) (P : Polynomial S) :
    ∃ c : ℕ, ∀ i x, P.map (u i) ≠ 0 → P.eval₂ (u i) x = 0 → tangent_size (X i ^ c) x := by
  obtain ⟨c, hc⟩ := eventually_norm_sub_fderiv_le_second_variable hX (fun (j : Fin (P.natDegree + 1)) i => u i (P.coeff j)) fun j => hu _
  exact ⟨_, fun i x P0 r => algebra_bound_mono (coordinate_derivative_of_simple_root P0 (Nat.lt_succ_of_le Polynomial.natDegree_map_le)
    (fun j => by rw [Polynomial.coeff_map]; exact hc j i) (by rwa [Polynomial.IsRoot, Polynomial.eval_map])) (exists_uniform_valuation_bound_of_is_algebraic (hX i) _ c)⟩
theorem algebraic_const_mem (h : IsAlgebraic ℤ x) : (fun _ => x) ∈ OrthogonalTripotentDecomposition hX := by
  obtain ⟨P, P0, r⟩ := h
  exact (exists_uniform_power_bound_for_roots hX (fun _ => algebraMap ℤ ℂ) (fun s => intCast_mem _ s) P).imp fun c h i =>
    h i x ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 P0) r
omit hX

def co (ν : σ →₀ ℕ) : (ι → MvPowerSeries σ ℂ) →+ ι → ℂ := .mk' (fun f i => coeff ν (f i)) fun _ _ => funext fun _ => map_add _ _ _
variable [DecidableEq σ] (F : Subring (ι → ℂ))
theorem coefficient_mul_convolution (ν : σ →₀ ℕ) (a b : ι → MvPowerSeries σ ℂ) :
    co ν (a * b) = ∑ z ∈ Finset.HasAntidiagonal.antidiagonal ν, co z.1 a * co z.2 b := funext fun i => by
  rw [Finset.sum_apply]; exact coeff_mul _ _ _
theorem coefficient_bound_of_algebraic_independence {ν : σ →₀ ℕ} {z} (h : z ∈ Finset.HasAntidiagonal.antidiagonal ν) : z.1.degree + z.2.degree = ν.degree := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, map_add]
theorem coeff_monomial_family_mem (ν μ : σ →₀ ℕ) {z : ι → ℂ} (h : z ∈ F) : co ν (fun i => monomial μ (z i)) ∈ F := by
  show (fun i => coeff ν (monomial μ (z i))) ∈ F
  simp only [coeff_monomial]
  split_ifs
  exacts [h, F.zero_mem]
variable (σ) in
def AnalyticAutomorphyFactor (k : ℕ) : Subring (ι → MvPowerSeries σ ℂ) where
  carrier := {f | ∀ ν : σ →₀ ℕ, ν.degree < k → co ν f ∈ F}
  zero_mem' := fun _ _ => by rw [map_zero]; exact F.zero_mem
  one_mem' := fun ν _ => coeff_monomial_family_mem F ν 0 F.one_mem
  neg_mem' := fun h ν e => by rw [map_neg]; exact F.neg_mem (h ν e)
  add_mem' := fun h h' ν e => by rw [map_add]; exact F.add_mem (h ν e) (h' ν e)
  mul_mem' := fun h h' ν e => by
    rw [coefficient_mul_convolution]
    exact sum_mem fun z hz => by have := coefficient_bound_of_algebraic_independence hz; exact F.mul_mem (h _ (by omega)) (h' _ (by omega))
variable {F} {k : ℕ} {a b : ι → MvPowerSeries σ ℂ}
theorem automorphy_factor_antitone {k' : ℕ} (e : k ≤ k') (h : a ∈ AnalyticAutomorphyFactor σ F k') : a ∈ AnalyticAutomorphyFactor σ F k := fun ν l => h ν (l.trans_le e)
theorem monomial_family_mem_automorphy_factor (μ : σ →₀ ℕ) {z : ι → ℂ} (h : z ∈ F) : (fun i => monomial μ (z i)) ∈ AnalyticAutomorphyFactor σ F k := fun ν _ => coeff_monomial_family_mem F ν μ h
theorem constant_mem_automorphy_factor {z : ι → ℂ} (h : z ∈ F) : (fun i => C (z i)) ∈ AnalyticAutomorphyFactor σ F k := monomial_family_mem_automorphy_factor 0 h
theorem mul_mem_analytic_automorphy_factor (h : a ∈ AnalyticAutomorphyFactor σ F (k + 1)) (h0 : co 0 a = 0) (h' : b ∈ AnalyticAutomorphyFactor σ F k) : a * b ∈ AnalyticAutomorphyFactor σ F (k + 1) := fun ν e => by
  rw [coefficient_mul_convolution]
  refine sum_mem fun z hz => ?_
  have := coefficient_bound_of_algebraic_independence hz
  by_cases y : z.1 = 0
  · rw [y, h0, zero_mul]; exact F.zero_mem
  · have := mt (Finsupp.degree_eq_zero_iff _).1 y
    exact F.mul_mem (h _ (by omega)) (h' _ (by omega))
theorem coeff_mul_sub_mem (h : a ∈ AnalyticAutomorphyFactor σ F k) (h' : b ∈ AnalyticAutomorphyFactor σ F k) {ν : σ →₀ ℕ} (h0 : ν ≠ 0) (e : ν.degree ≤ k) :
    co ν (a * b) - (co 0 a * co ν b + co ν a * co 0 b) ∈ F := by
  have s : ({(0, ν), (ν, 0)} : Finset _) ⊆ Finset.HasAntidiagonal.antidiagonal ν := by simp [Finset.insert_subset_iff]
  rw [coefficient_mul_convolution, ← Finset.sum_sdiff s, Finset.sum_pair fun e => h0 (congrArg Prod.snd e), add_sub_cancel_right]
  refine sum_mem fun z hz => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hz
  have := coefficient_bound_of_algebraic_independence h1
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1
  have : z.1.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).1 fun y => h2 (by simp [Prod.ext_iff, ← h1, y])
  have : z.2.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).1 fun y => h2 (by simp [Prod.ext_iff, ← h1, y])
  exact F.mul_mem (h _ (by omega)) (h' _ (by omega))
theorem coeff_pderiv_eq_shift_mul (j : σ) (ν : σ →₀ ℕ) : co ν (fun i => pderiv j (a i)) = co (ν + Finsupp.single j 1) a * ((ν j + 1 : ℕ) : ι → ℂ) :=
  funext fun i => (coeff_pderiv _ _).trans (by rw [← Nat.cast_succ]; rfl)
theorem pderiv_mem_analytic_automorphy_factor (j : σ) (h : a ∈ AnalyticAutomorphyFactor σ F (k + 1)) : (fun i => pderiv j (a i)) ∈ AnalyticAutomorphyFactor σ F k := fun ν e => by
  rw [coeff_pderiv_eq_shift_mul]
  exact F.mul_mem (h _ (by rw [map_add, Finsupp.degree_single]; omega)) (natCast_mem F _)
theorem mem_succ_of_partial_derivatives_mem (hF : ∀ z ∈ F, z⁻¹ ∈ F) (h0 : co 0 a ∈ F) (h : ∀ j, (fun i => pderiv j (a i)) ∈ AnalyticAutomorphyFactor σ F k) :
    a ∈ AnalyticAutomorphyFactor σ F (k + 1) := fun ν e => by
  by_cases z : ν = 0
  · exact z ▸ h0
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 z
  obtain ⟨ν, rfl⟩ : ∃ ν', ν = ν' + Finsupp.single j 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hj))).symm⟩
  rw [map_add, Finsupp.degree_single] at e
  have := F.mul_mem (h j ν (by omega)) (hF _ (natCast_mem F (ν j + 1)))
  rw [coeff_pderiv_eq_shift_mul] at this
  convert this using 1
  exact funext fun i => (mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 (ν j).succ_ne_zero) _).symm

end finite_scale_index.PadicLieComparison.analytic_slice_decomposition
