import P.DerivationFinsetProd_M31363
import P.NormKroneckerEqMul_M76228
import P.PowerGrowthEstimateOfLePow_M01055
import P.CompatibleLevelOperators_M07053
import P.TrdegOfIndependentCoordinatePolynomial_M99235

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily
open finite_scale_index Matrix
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124 eval_comp_const com_120 RationalLieEmbedding ModularDivisibilityData EquivariantThetaMap ValuationPullbackBounds has_valuation_pullback_bounds)
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def signed_level_set_estimate {X : Prop} {P : ℕ → Prop} (_ : X → SiegelGeometry.ThresholdIndexedPath P) := P
def backward_orbit_bound {X : Prop} {P : ℕ → ℕ → Prop} (_ : X → SiegelGeometry.ThresholdIndexedPath fun M => ∃ c, P M c) := P
instance sized_integral_lie_bracket (n : ℕ) : Sized_1 (IntegralLieBracket n) := ⟨fun L => (WeightedIrreducibilityBounds n).eve_100 (WeightedIrreducibilityBounds L.c)⟩
instance sized_hypersurface_presentation : Sized_1 IsHypersurfacePresentation := ⟨fun D => .reindex_bounded_family fun R => ContainsSpecialLinear_1 R ∧ projective_point_field_condition D.L R ∧ dependent_automorphy_entries ℝ R D.y₀⟩
def coordinate_coefficient_family {σ K : Type} [CommRing K] (x : σ → K) : BoundedCoefficientFamily := ⟨fun R => ∀ i, is_dependent_over_set R (x i), fun h l i =>
  let ⟨P, a, b, c, d⟩ := h i; ⟨P, a, b.trans l, fun j => (c j).trans (by exact_mod_cast l), d⟩⟩
def hypersurface_coefficient_family_1 (D : IsHypersurfacePresentation) : BoundedCoefficientFamily := .reindex_bounded_family fun R => ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.ComplexVectorPairData D.L J E A ⊤),
  Lie.complex_matrix_function_condition E ∧ P.Full_1 ∧ Aᵀ = A ∧ 2 ≤ r ∧ E ≤ IntermediateField.adjoin ℚ {z ∈ E | is_dependent_over_set R z} ∧ ∀ i, (coordinate_coefficient_family (P.e i)).p R ∧ (coordinate_coefficient_family (P.f i)).p R
abbrev complex_polynomial_condition_2 (D : IsHypersurfacePresentation) : BoundedCoefficientFamily := (WeightedIrreducibilityBounds D).eve_100 (hypersurface_coefficient_family_1 D)
abbrev hypersurface_coefficient_family (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) : BoundedCoefficientFamily := (complex_polynomial_condition_2 D).eve_100 ((coordinate_coefficient_family y).eve_100 (WeightedIrreducibilityBounds t))
abbrev integral_matrix_candidates {n : ℕ} (H : IsHypersurfacePresentation) (φ : Matrix (Fin n) (Fin H.n) ℚ) (c : complex_coordinate_condition n ℝ) : BoundedCoefficientFamily := (WeightedIrreducibilityBounds H).eve_100 ((WeightedIrreducibilityBounds φ).eve_100 (coordinate_coefficient_family c))
section
variable {D : IsHypersurfacePresentation} {m k : ℕ} (ρ : Fin D.n → transform_compatible m ℚ) (ψ a : transform_compatible m ℚ)
def bounded_matrix_coefficient_family (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : transform_compatible m ℚ) : BoundedCoefficientFamily := .reindex_bounded_family fun R => ∃ Ψ : transform_compatible m (MvPolynomial (Fin m × Fin m) ℚ),
  (∀ i j, ZeroFreePolydisc R (Ψ i j)) ∧ norm_sq_mul_pow_le_sum_of_squares (fun h : EquivariantThetaMap ρ ψ a 0 φ e => h.ext) Ψ
abbrev matrix_coefficient_family_1 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : transform_compatible m ℚ) : BoundedCoefficientFamily := (WeightedIrreducibilityBounds e).eve_100 (bounded_matrix_coefficient_family ρ ψ a φ e)
variable (y : complex_coordinate_condition D.n ℝ) (z : transform_compatible m ℝ) (t : Fin 2 → transform_compatible D.n ℚ) (e : Fin 2 → transform_compatible m ℚ)
abbrev IntegralMatrixRealization : BoundedCoefficientFamily := (hypersurface_coefficient_family D y t).eve_100 ((WeightedIrreducibilityBounds m).eve_100 ((WeightedIrreducibilityBounds ρ).eve_100 ((WeightedIrreducibilityBounds ψ).eve_100 ((WeightedIrreducibilityBounds a).eve_100 ((coordinate_coefficient_family fun p : _ × _ => z p.1 p.2).eve_100 (WeightedIrreducibilityBounds e))))))
def bounded_family_transfer (Q : BoundedCoefficientFamily → Prop) : Prop := ModularDivisibilityData ρ ψ a y z t e ∧ Q (IntegralMatrixRealization ρ ψ a y z t e) ∧ ∀ i, ∃ H φ c y' t', RationalLieEmbedding D (t i) H φ c ∧ polynomial_differentiation_condition_1.CutOutInWeight_1 H y' t' ∧
  Q ((hypersurface_coefficient_family H y' t').eve_100 (integral_matrix_candidates H φ c)) ∧ ∀ j, ∃ H' φ' c' e', RationalLieEmbedding H (t' j) H' φ' c' ∧ e' * e i = e' ∧ (∀ b ∈ com_120 ρ a φ, b * com_124 e' = com_124 e' * b) ∧
    EquivariantThetaMap ρ ψ a (aeval_eq_zero_iff_of_prime_relation φ y' + c) (φ * φ') e' ∧ Q ((integral_matrix_candidates H' φ' c').eve_100 (matrix_coefficient_family_1 ρ ψ a (φ * φ') e'))
end
def paired_matrix_coefficients (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) : BoundedCoefficientFamily := .reindex_bounded_family fun R => ∃ m ρ ψ a z e, bounded_family_transfer (m := m) ρ ψ a y z t e (·.p R)
abbrev IsSymplecticLatticeComparison (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) (t : Fin 2 → transform_compatible D.n ℚ) : BoundedCoefficientFamily := (hypersurface_coefficient_family D y t).eve_100 (paired_matrix_coefficients D y t)
def hypersurface_coefficients (D : IsHypersurfacePresentation) : BoundedCoefficientFamily := .reindex_bounded_family fun R => ∃ y t, ValuationPullbackBounds D y t ∧ (IsSymplecticLatticeComparison D y t).p R
def matrix_coefficient_family {H : IsHypersurfacePresentation} (s : transform_compatible H.n ℚ) : BoundedCoefficientFamily := .reindex_bounded_family fun R => ∃ H' φ' c', RationalLieEmbedding H s H' φ' c' ∧ (integral_matrix_candidates H' φ' c').p R
instance sized_compatible_level_operators {D : IsHypersurfacePresentation} {t} : Sized_1 (is_adjoint_weight_basis.CompatibleLevelOperators D t) := ⟨fun W => .all fun i => ((hypersurface_coefficient_family (W.H i) (W.y i) (W.s i)).eve_100 (integral_matrix_candidates (W.H i) (W.φ i) (W.c i))).eve_100
  (.all fun j => matrix_coefficient_family (W.s i j))⟩
variable [Sc] {S T U : BoundedCoefficientFamily} {i j k : ℕ} {β : Type} {F : β → BoundedCoefficientFamily} {P Q : β → Prop}
theorem exists_independent_subfamily_span_eq {X : (BoundedCoefficientFamily → Prop) → Prop} (m : ∀ Q Q' : BoundedCoefficientFamily → Prop, (∀ T, Q T → Q' T) → X Q → X Q') (o : X fun _ => True) :
    X (EtaleSolution (.reindex_bounded_family fun R => X (·.p R)) · 0) := by
  classical
  by_cases h : ∃ R, X (·.p R)
  · exact m _ _ (fun T t => ⟨fun R ⟨r, l, x⟩ => T.mono t ((Nat.find_min' h x).trans l)⟩) (Nat.find_spec h)
  · exact m _ _ (fun T _ => ⟨fun R ⟨r, _, x⟩ => (h ⟨r, x⟩).elim⟩) o
theorem exists_pullback_parameters {D y t} (h : ValuationPullbackBounds D y t) : ∃ m ρ ψ a z e, bounded_family_transfer (m := m) ρ ψ a y z t e (EtaleSolution (paired_matrix_coefficients D y t) · 0) :=
  exists_independent_subfamily_span_eq (X := fun Q => ∃ m ρ ψ a z e, bounded_family_transfer (m := m) ρ ψ a y z t e Q) (fun _ _ q ⟨m, ρ, ψ, a, z, e, d, s, u⟩ => ⟨m, ρ, ψ, a, z, e, d, q _ s, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, h3, v⟩ := u i; ⟨H, φ, c, y', t', h1, h2, q _ h3, fun j =>
      let ⟨H', φ', c', e', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := v j; ⟨H', φ', c', e', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, q _ polynomial_bound_of_joint_filtration⟩⟩⟩)
  (let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d, trivial, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1, h2, trivial, fun j => let ⟨H', φ', c', e', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := v j; ⟨H', φ', c', e', g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, trivial⟩⟩⟩)
theorem exists_etale_solution_of_valuation {D} (h : has_valuation_pullback_bounds D) : ∃ y t, ValuationPullbackBounds D y t ∧ EtaleSolution (hypersurface_coefficients D) (IsSymplecticLatticeComparison D y t) 0 :=
  exists_independent_subfamily_span_eq (X := fun Q => ∃ y t, ValuationPullbackBounds D y t ∧ Q (IsSymplecticLatticeComparison D y t)) (fun _ _ q ⟨y, t, a, b⟩ => ⟨y, t, a, q _ b⟩) (let ⟨y, t, a⟩ := h; ⟨y, t, a, trivial⟩)
theorem integral_matrix_candidate_comparison {H : IsHypersurfacePresentation} {s} (h : ∃ H' φ' c', RationalLieEmbedding H s H' φ' c') : ∃ H' φ' c', RationalLieEmbedding H s H' φ' c' ∧ EtaleSolution (matrix_coefficient_family s) (integral_matrix_candidates H' φ' c') 0 :=
  exists_independent_subfamily_span_eq (X := fun Q => ∃ H' φ' c', RationalLieEmbedding H s H' φ' c' ∧ Q (integral_matrix_candidates H' φ' c')) (fun _ _ q ⟨x, y, t, a, b⟩ => ⟨x, y, t, a, q _ b⟩)
    (let ⟨x, y, t, a⟩ := h; ⟨x, y, t, a, trivial⟩)
theorem EtaleSolution.matrix_evaluations_eq_on_domain (b : EtaleSolution S (T.eve_100 U) i) : EtaleSolution S T i := ⟨fun R s => (b.le R s).1⟩
theorem EtaleSolution.r (b : EtaleSolution S (T.eve_100 U) i) : EtaleSolution S U i := ⟨fun R s => (b.le R s).2⟩
instance (priority := 90) has_normalized_inverse_data.weighted_sum_on_count_fibre {V : BoundedCoefficientFamily} [x : EtaleSolution V (T.eve_100 U) i] {W : BoundedCoefficientFamily} [z : GeneratedFunctionAlgebra (T.eve_100 U) W] [y : has_normalized_inverse_data S V j] : has_normalized_inverse_data S W (Nat.add i j) :=
  ⟨fun R s => W.mono (z.le _ (x.le _ (y.le R s))) (iterate_add_2 i j R).ge⟩
instance has_normalized_inverse_data.inst_normalized_inverse_data_linear {D : IsHypersurfacePresentation} [has_normalized_inverse_data S (WeightedIrreducibilityBounds D) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds D.L) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds D) fun _ ⟨_, l, h⟩ =>
  ⟨h.2.1.1.trans l, fun a b c => le_trans (Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2.1.2 a b c)) l⟩
instance has_normalized_inverse_data.exi_145 {D : IsHypersurfacePresentation} [has_normalized_inverse_data S (WeightedIrreducibilityBounds D) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds D.n) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds D.L) fun _ h => h.1
instance has_normalized_inverse_data.exists_equivariant_coordinate_algebra {n : ℕ} {L : IntegralLieBracket n} [has_normalized_inverse_data S (WeightedIrreducibilityBounds L) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds L.c) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds L) fun _ h => h.2
theorem EtaleSolution.eq {α : Type} [Sized_1 α] {a b : α} (h : a = b) : EtaleSolution (WeightedIrreducibilityBounds b) (WeightedIrreducibilityBounds a) 0 := ⟨fun _ e => h ▸ e⟩
instance (priority := 70) has_normalized_inverse_data.lam {α γ : Type} [Sized_1 γ] {f : α → γ} [x : ∀ z, has_normalized_inverse_data S (WeightedIrreducibilityBounds (f z)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (no_index f)) i := ⟨fun R s z => (x z).le R s⟩
instance has_normalized_inverse_data.all {α : Type} {f : α → BoundedCoefficientFamily} [x : ∀ z, has_normalized_inverse_data S (f z) i] : has_normalized_inverse_data S (.all f) i := ⟨fun R s z => (x z).le R s⟩
instance has_normalized_inverse_data.normalized_inverse_data_fin_val {n : ℕ} {s : Fin n} [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds s.1) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds n) fun _ h => s.2.le.trans h
instance has_normalized_inverse_data.normalized_inverse_option {ι : Type} [Fintype ι] [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card ι + 1)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (Fintype.card (Option ι))) i :=
  .eval_inclusion_eq_comp_map (x := x) fun _ h => (Fintype.card_option (α := ι)).trans_le h
instance has_normalized_inverse_data.diagonal_exponent_le_add_one {n a : ℕ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds n) i] : has_normalized_inverse_data S (bounded_predicate_family fun c => n ≤ c + a) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds n) fun _ h _ m => le_add_right (le_trans h m)
instance has_normalized_inverse_data.int_cast_matrix_mul {a b : ℤ} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a.natAbs * b.natAbs)) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (a * b)) i := .eval_inclusion_eq_comp_map (x := x) fun _ h => (Int.natAbs_mul a b).trans_le h
instance has_normalized_inverse_data.normalized_inverse_data_integer_index {a : ℕ} [x : has_normalized_inverse_data S (WeightedIrreducibilityBounds a) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (no_index (OfNat.ofNat a : ℤ))) i := x
theorem conjugate_diagonal_quadratic_le (q : ℚ) : |q| ≤ q.num.natAbs := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
instance has_normalized_inverse_data.normalized_inverse_data_nat_ceil {q : ℚ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds q) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds ⌈q⌉₊) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds q) fun _ h =>
  Nat.ceil_le.2 ((le_abs_self q).trans ((conjugate_diagonal_quadratic_le q).trans (Nat.cast_le.2 h.1)))
instance has_normalized_inverse_data.exists_positive_trace_ratio {q : ℚ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds q) i] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (q : ℝ)) i := .eval_inclusion_eq_comp_map (T := WeightedIrreducibilityBounds q) fun R h =>
  show |(q : ℝ)| ≤ R by exact_mod_cast (conjugate_diagonal_quadratic_le q).trans (Nat.cast_le.2 h.1)
instance has_normalized_inverse_data.normalized_inverse_mul {p q : ℚ} [has_normalized_inverse_data S (WeightedIrreducibilityBounds p) i] [has_normalized_inverse_data S (WeightedIrreducibilityBounds q) j] : has_normalized_inverse_data S (WeightedIrreducibilityBounds (p * q)) (Nat.add 1 (Nat.add i j)) := .valuation_sum_mul_le_1 (T := WeightedIrreducibilityBounds p) (U := WeightedIrreducibilityBounds q) fun R h h' =>
  ⟨le_trans (by rw [Rat.mul_num]; exact (Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_mul _ _).le) ((Nat.mul_le_mul h.1 h'.1).trans (exists_uniform_valuation_bound_of_is_algebraic R).2.1),
    (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)).trans ((Nat.mul_le_mul h.2 h'.2).trans (exists_uniform_valuation_bound_of_is_algebraic R).2.1)⟩
theorem derivation_coordinate_valuation (c : ℕ → ℕ) (n : ℕ) : determinant_product_equations (WeightedIrreducibilityBounds ((Finset.range (n + 1)).sup c)) 0 WeightedIrreducibilityBounds (· ∈ upperBounds (c '' Set.Iic n)) :=
  ⟨(Finset.range (n + 1)).sup c, by rintro _ ⟨m, l, rfl⟩; exact Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
theorem integral_unfold_periodization {P : ℕ → ℕ → Prop} (h : ∀ m, determinant_product_equations (WeightedIrreducibilityBounds m) k WeightedIrreducibilityBounds (P m)) (n : ℕ) : determinant_product_equations (WeightedIrreducibilityBounds n) k WeightedIrreducibilityBounds fun c₀ => ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c b hc using fun m => (h m).ex
  exact .intro ((Finset.range (n + 1)).sup c) (b := ⟨fun R s => Finset.sup_le fun m l => (b m).le R
    ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans s)⟩) fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩
theorem determinant_product_equations.mul_vec_mem_ideal_1 (f : ∀ c, P c → Q c) (h : determinant_product_equations S k F P) : ∃ c, Q c := h.padic_complex_valuation_partial_deriv.imp f
theorem determinant_product_equations.le {b : ℕ} {P : ℕ → Prop} (h : ∃ c ≤ b, P c) : determinant_product_equations (WeightedIrreducibilityBounds b) 0 WeightedIrreducibilityBounds P := let ⟨c, l, h⟩ := h; .intro c (b := .transfer_definable_iff_from_distinguished_model l) h
theorem contains_special_linear_of_tuple_bound (R : ℕ) : ContainsSpecialLinear_1 (complex_scalar_tuple_condition 2 R) := (has_normalized_inverse_data.bounded_projection_nat_cast (S := .top) (a := 65536)).le R trivial
theorem generated_subring_le (j R : ℕ) : A j R ≤ complex_scalar_tuple_condition j R := Monotone.iterate_le_of_le (ack_mono_right 6) Sc.le j R
theorem determinant_product_equations.exi_138 (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear_1 R → S.p R → ∃ c, (F c).p (complex_scalar_tuple_condition j R) ∧ P c) : determinant_product_equations S (Nat.add j 2) F P :=
  .reindex_bounded_family o fun R s => iterate_add_2 j 2 R ▸ h _ (contains_special_linear_of_tuple_bound R) (S.mono s (le_expanded_bound_of_level_le 2 R))
theorem determinant_product_equations.to_lang_silverman_variety (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear_1 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c) : determinant_product_equations S (Nat.add j 2) F P :=
  .exi_138 o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (generated_subring_le j R), x.2⟩
theorem Int_100.reindex_bounded_family {f : ℕ → ℕ} (h : ∃ c, ∀ X, 2 ≤ X → f X ≤ X ^ c) : Int_100 f := annihilation_scalar_extension h
theorem exists_nat_ge_real (x : ℝ) : determinant_product_equations (WeightedIrreducibilityBounds x) 0 WeightedIrreducibilityBounds fun n : ℕ => x ≤ n := ⟨⌈x⌉₊, Nat.le_ceil x⟩
theorem determinant_product_equations_lt_nat (x : ℝ) : determinant_product_equations (WeightedIrreducibilityBounds x) 9 WeightedIrreducibilityBounds fun n : ℕ => x < n := ⟨⌈x⌉₊ + 1, (Nat.le_ceil x).trans_lt (by simp)⟩
theorem determinant_product_equations_lt_two_pow (x : ℝ) : determinant_product_equations (WeightedIrreducibilityBounds x) 0 WeightedIrreducibilityBounds fun n : ℕ => x < 2 ^ n := ⟨⌈x⌉₊, (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
def ThresholdIndexedPath (k : ℕ) (S : BoundedCoefficientFamily) (P : ℕ → Prop) : Prop := determinant_product_equations S k WeightedIrreducibilityBounds fun M₀ : ℕ => 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
theorem ThresholdIndexedPath.eve_100 {P Q : ℕ → Prop} (a : ThresholdIndexedPath i S P) (b : ThresholdIndexedPath j T Q) : ThresholdIndexedPath (Nat.add 1 (Nat.add i j)) (S.eve_100 T) fun M => P M ∧ Q M := by
  obtain ⟨x, u, x0, a⟩ := a.ex
  obtain ⟨y, v, frame_residual, b⟩ := b.ex
  have : has_normalized_inverse_data (S.eve_100 T) (WeightedIrreducibilityBounds x) i := ⟨fun R s => u.le R s.1⟩
  have : has_normalized_inverse_data (S.eve_100 T) (WeightedIrreducibilityBounds y) j := ⟨fun R s => v.le R s.2⟩
  exact .intro (x * y) (b := ⟨(has_normalized_inverse_data.mul (i := i) (j := j)).le⟩) ⟨Nat.mul_pos x0 frame_residual, fun M m d =>
    ⟨a M m ((Nat.dvd_mul_right x y).trans d), b M m ((Nat.dvd_mul_left y x).trans d)⟩⟩
def valuation_reduction_principle : Prop := ∀ g, determinant_product_equations (WeightedIrreducibilityBounds g) (arithmetic_function_family_of_intertwining 1) Moc_103 (norm_sq_mul_pow_le_sum_of_squares fun h : SiegelGeometry.valuation_reduction_principle => h g)
def absolute_value_hypothesis : Prop := ∀ g (c : ℝ), 0 < c → ThresholdIndexedPath (arithmetic_function_family_of_intertwining 1) ((WeightedIrreducibilityBounds g).eve_100 (Moc_103 c)) fun M => 4 ∣ M ∧ ∃ 𝒯, SiegelGeometry.Base g M c 𝒯
def unlikely_intersection_height_bound_2 : Prop := ∀ g, ThresholdIndexedPath (arithmetic_function_family_of_intertwining 1) (WeightedIrreducibilityBounds g) (signed_level_set_estimate fun h : SiegelGeometry.unlikely_intersection_height_bound_2 => h g)
def smoothness_condition : Prop := ∀ g, ThresholdIndexedPath (arithmetic_function_family_of_intertwining 1) (WeightedIrreducibilityBounds g) (signed_level_set_estimate fun h : SiegelGeometry.smoothness_condition => h g)
def weighted_degree_sequence_condition : Prop := ∀ g, ThresholdIndexedPath (arithmetic_function_family_of_intertwining 1) (WeightedIrreducibilityBounds g) fun M => determinant_product_equations ((WeightedIrreducibilityBounds g).eve_100 (WeightedIrreducibilityBounds M)) (arithmetic_function_family_of_intertwining 1) WeightedIrreducibilityBounds (backward_orbit_bound (fun h : SiegelGeometry.finite_place_chordal_distance_properties.weighted_degree_sequence_condition => h g) M)
instance valuation_reduction_principle.coe : Coe valuation_reduction_principle SiegelGeometry.valuation_reduction_principle := ⟨fun h g => (h g).padic_complex_valuation_partial_deriv⟩
instance absolute_value_hypothesis.coe : Coe absolute_value_hypothesis SiegelGeometry.absolute_value_hypothesis := ⟨fun h g c p => (h g c p).padic_complex_valuation_partial_deriv⟩
instance smoothness_condition.coe : Coe smoothness_condition SiegelGeometry.smoothness_condition := ⟨fun h g => (h g).padic_complex_valuation_partial_deriv⟩
end PolynomialMethods.FiniteVariableFamily
