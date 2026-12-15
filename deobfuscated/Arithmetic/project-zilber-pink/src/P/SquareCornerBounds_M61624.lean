import P.ScaledMulMemFiltration_M32929
import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open L (SurjectiveParabolicLieEndomorphism)

structure Val (K : Type) [Field K] where
  ν : AbsoluteValue K ℝ
  nonarchimedean_sum_le_one_mul : IsNonarchimedean ν
def exists_homogeneous_polynomial_over_algebra (l : ℕ) [Fact l.Prime] : Val ℚ_[l] := ⟨NormedField.toAbsoluteValue _, IsUltrametricDist.isNonarchimedean_norm⟩
section
variable {n : ℕ} (L : IntegralLieBracket n) {K : Type} [Field K] (v : Val K) {ι κ μ : Type}
def Ari_100 (r : ℝ) (x : ι → K) : Prop := ∀ i, v.ν (x i) ≤ r
def SeparatingLevelCoordinates (r : ℝ) (A : Matrix ι κ K) : Prop := ∀ i j, v.ν (A i j) ≤ r
def SquareCornerBounds (r : ℝ) (P Q : Submodule K (complex_coordinate_condition n K)) : Prop := ∀ x ∈ P, ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ Q, Ari_100 v s y ∧ Ari_100 v (r * s) (x - y)
variable {v} {r s : ℝ}
theorem log_sum_le_weighted_fibre_sum {f : ι → K} (t : Finset ι) (h0 : 0 ≤ r) (h : ∀ i ∈ t, v.ν (f i) ≤ r) : v.ν (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (v.ν · ≤ r) (fun a b p q => (v.nonarchimedean_sum_le_one_mul a b).trans (max_le p q)) (by simpa using h0) h
theorem Ari_100.add {x y : ι → K} (a : Ari_100 v r x) (b : Ari_100 v r y) : Ari_100 v r (x + y) := fun i => (v.nonarchimedean_sum_le_one_mul _ _).trans (max_le (a i) (b i))
theorem SeparatingLevelCoordinates.add {A B : Matrix ι κ K} (a : SeparatingLevelCoordinates v r A) (b : SeparatingLevelCoordinates v r B) : SeparatingLevelCoordinates v r (A + B) := fun i => Ari_100.add (a i) (b i)
theorem SeparatingLevelCoordinates.exi_110 [Fintype κ] {A : Matrix ι κ K} {x : κ → K} (a : SeparatingLevelCoordinates v r A) (b : Ari_100 v s x) (p : 0 ≤ r) (q : 0 ≤ s) :
    Ari_100 v (r * s) (A *ᵥ x) := fun i => log_sum_le_weighted_fibre_sum _ (mul_nonneg p q) fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul (a i j) (b j) (v.ν.nonneg _) p)
theorem SeparatingLevelCoordinates.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (a : SeparatingLevelCoordinates v r A) (b : SeparatingLevelCoordinates v s B) (p : 0 ≤ r) (q : 0 ≤ s) :
    SeparatingLevelCoordinates v (r * s) (A * B) := fun i j => a.exi_110 (x := fun k => B k j) (fun k => b k j) p q i
theorem separating_identity : SeparatingLevelCoordinates v 1 (1 : transform_compatible n K) := fun i j => by rw [one_apply]; split_ifs <;> simp
variable (v)
def wt (h : complex_coordinate_condition n K) (i : ℤ) : Submodule K (complex_coordinate_condition n K) := Module.End.eigenspace (ad L K h).mulVecLin i
def lo (h : complex_coordinate_condition n K) (i : ℤ) : Submodule K (complex_coordinate_condition n K) := ⨆ j ≤ i, wt L h j
def IntegralMatrixRealization (c : ℕ) (h : complex_coordinate_condition n K) : Prop := ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i = ⊤
def AffineRelationSystem (c : ℕ) (b : ℝ) : Prop := n + 2 ≤ c ∧ 1 ≤ b * v.ν ((2 * c).factorial * (scaled_mul_mem_filtration L K).det)
def exists_common_valuation_denominator (K : Type) [Field K] : Set (transform_compatible n K) := {z | ∀ x, z * ad L K x = ad L K x * z}
def smooth_mollifier_commutator_deriv_bound (S : Set (transform_compatible n K)) : Subgroup (GL (Fin n) K) := (Submonoid.centralizer S).units
def projection_sum_smul_eq_self (x : complex_coordinate_condition n K) : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | g *ᵥ x = x}, fun a b => by rw [Set.mem_setOf_eq, ← mulVec_mulVec, b, a]⟩, one_mulVec x⟩
def G (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | SurjectiveParabolicLieEndomorphism L g}, SurjectiveParabolicLieEndomorphism.mul⟩, fun x => by rw [one_mul, mul_one, one_mulVec]⟩ ⊓ smooth_mollifier_commutator_deriv_bound (exists_common_valuation_denominator L K)
def bounded_linear_family (r : ℝ) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | SeparatingLevelCoordinates v 1 g ∧ SeparatingLevelCoordinates v |r| (g - 1)}, fun {g h} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, by
    rw [show g * h - 1 = g * (h - 1) + (g - 1) by noncomm_ring]
    exact SeparatingLevelCoordinates.add (one_mul |r| ▸ a.1.mul b.2 one_pos.le (abs_nonneg r)) a.2⟩⟩, separating_identity, fun i j => by simp⟩
def preserves_product_and_polynomial (h : complex_coordinate_condition n K) (r : ℝ) : Subgroup (GL (Fin n) K) := Submonoid.units ⟨⟨{g | SeparatingLevelCoordinates v 1 g ∧
    ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (|r| * s) (g *ᵥ x - y)}, fun {g g'} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, fun i x m s p q => by
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := b.2 i x m s p q
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := a.2 i y mixed_anticommutator_eq_scaled_delta s p y2
    refine ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, ?_⟩
    rw [show (g * g') *ᵥ x - z = g *ᵥ (g' *ᵥ x - y) + (g *ᵥ y - z) by rw [mulVec_sub, mulVec_mulVec]; abel]
    exact Ari_100.add (one_mul (|r| * s) ▸ a.1.exi_110 h_le_4472 one_pos.le (by positivity)) unit_equation_ratio_height_le⟩⟩,
  separating_identity, fun i x m s p q => ⟨x, m, q, fun j => by simp; positivity⟩⟩
def has_normalized_inverse_data (b : ℝ) (g : GL (Fin n) K) : Prop := SeparatingLevelCoordinates v b g.1 ∧ SeparatingLevelCoordinates v b g⁻¹.1
variable [CharZero K]
def determinant_product_equations (y : complex_coordinate_condition n K) (g : GL (Fin n) K) : Prop := IsNilpotent (ad L K y) ∧ g.1 = IsNilpotent.exp (ad L K y)
def arithmetic_matrix_subgroup (K : Type) [Field K] [CharZero K] : Subgroup (GL (Fin n) K) := .closure {g | ∃ y, determinant_product_equations L y g}
def PeriodIsogenyData (c : ℕ) (V : Submodule K (complex_coordinate_condition n K)) (h : complex_coordinate_condition n K) (r : ℝ) (u : GL (Fin n) K) : Prop := ∃ s : List (GL (Fin n) K),
  s.length ≤ c ∧ u = s.prod ∧ ∀ g ∈ s, ∃ y ∈ V ⊓ lo L (-h) (-1), Ari_100 v r y ∧ determinant_product_equations L y g
structure SelfAdjointLieProjection (c : ℕ) (e : transform_compatible n K) (h x E F : complex_coordinate_condition n K) (B : Prop) : Prop where
  clear_denominators_of_polynomial_relation : e * e = e ∧ eᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0)
  mem : e *ᵥ h = h ∧ e *ᵥ E = E ∧ e *ᵥ F = F ∧ ad L K (x - e *ᵥ x) * e = 0 ∧ h ≠ 0 ∧ E ≠ 0
  conjugate_matrix_action_bound : IntegralMatrixRealization L c h ∧ IntegralMatrixRealization L 2 x ∧ x ∈ wt L h 0 ∧ E ∈ wt L h 0 ∧ F ∈ wt L h 0
  differential_bound_of_chart_power : ∀ y i k, e *ᵥ y = y → y ∈ wt L h i → y ∈ wt L x k → y ≠ 0 → i ≠ 0 → |k| ≤ 1 ∧ (¬ B → 0 ≤ i * k)
  one : ¬ B → E ∈ wt L x 1
  two : B → e *ᵥ x = x ∧ E ∈ wt L x 2 ∧ F ∈ wt L x (-2) ∧ ad L K E *ᵥ F = x ∧
    ∃ m, ∀ y i, e *ᵥ y = y → y ∈ wt L h i → y ≠ 0 → i = 0 ∨ |i| = m
end

def lie_valuation_induction (P : ℕ → ℕ → ∀ {n : ℕ} (_ : IntegralLieBracket n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, ∃ C, ∀ n (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), AffineRelationSystem L v c b → P c C L v b
def exists_adjoint_weight_projector : Prop := lie_valuation_induction fun c C n L K _ _ v b => ∀ h, IntegralMatrixRealization L c h → Ari_100 v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  SeparatingLevelCoordinates v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : complex_coordinate_condition n K))
def polynomial_methods_intermediate_field_condition : Prop := lie_valuation_induction fun _ C n L K _ _ v b => arithmetic_matrix_subgroup L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), determinant_product_equations L y g → SurjectiveParabolicLieEndomorphism L k.1 → determinant_product_equations L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, determinant_product_equations L y g ∧ determinant_product_equations L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → Ari_100 v r y → SeparatingLevelCoordinates v (b ^ C * r) (g.1 - 1)
def polynomial_scale_condition_1 : Prop := lie_valuation_induction fun c C _ L K _ _ v b => ∀ V h r, IntegralMatrixRealization L c h → Ari_100 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), Ari_100 v r m → ∃ u, PeriodIsogenyData L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, PeriodIsogenyData L v c V h r u → u ∈ arithmetic_matrix_subgroup L K ∧ SeparatingLevelCoordinates v (b ^ C * r) (u.1 - 1) ∧ PeriodIsogenyData L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', PeriodIsogenyData L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def differential_coordinate_value : Prop := lie_valuation_induction fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (complex_coordinate_condition n K)) (I : Set ℤ), IntegralMatrixRealization L c h → Ari_100 v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    SquareCornerBounds v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, PeriodIsogenyData L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def ComplexMatrixHypotheses : Prop := lie_valuation_induction fun c C _ L K _ _ v b => ∀ V h h' r s, IntegralMatrixRealization L c h → Ari_100 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → IntegralMatrixRealization L c h' → h' ∈ V → Ari_100 v s (h' - h) → b ^ C * r < 1 →
    (∀ i, SquareCornerBounds v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', PeriodIsogenyData L v c V h (b ^ C * r) u ∧ PeriodIsogenyData L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', PeriodIsogenyData L v c V h r u → PeriodIsogenyData L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, SquareCornerBounds v (b ^ C * r) (lo L h' i) (lo L h i) ∧ SquareCornerBounds v (b ^ C * r) (lo L h i) (lo L h' i)
def differential_integrality_1 : Prop := ∀ n (L : IntegralLieBracket n) (K : Type) [Field K] [CharZero K] c (S : Set (complex_coordinate_condition n K)), (scaled_mul_mem_filtration L K).det ≠ 0 →
  (∀ a ∈ S, IntegralMatrixRealization L c a ∧ ∀ b ∈ S, ad L K a *ᵥ b = 0) → S.encard ≤ ((2 * c + 1) ^ n : ℕ)
def count_of_invariant_set_family : Prop := ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (i j : ℕ), ∃ s : Finset (GL (Fin n) ℚ_[l]), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
  ∀ g ∈ G L ℚ_[l], has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) (l ^ j)⁻¹
def conjugate_rel_index_product_formula : Prop := ∀ (Z : Type) [Group Z] (K S : Subgroup Z) (t w : Z), w * t * w⁻¹ = t⁻¹ →
  (∀ z, K.relIndex (K.map (MulAut.conj z).toMonoidHom) ≠ 0) → K.relIndex S ≠ 0 → S.relIndex K ≠ 0 →
  let K₂ := K.map (MulAut.conj t).toMonoidHom
  S.relIndex K₂ ≠ 0 ∧ S.relIndex K₂ * K.relIndex S = S.relIndex K * K₂.relIndex S

section
variable {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime]
abbrev rational_transform_condition_1 (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
def prime_level_subgroup_1 (l : ℕ) [Fact l.Prime] : Subgroup (rational_transform_condition_1 n l) := bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ‖(3 : ℚ_[l])‖
structure LocalMatrixAlgebraData (l : ℕ) [Fact l.Prime] (c a β : ℕ) (B : Prop) (δ w t : rational_transform_condition_1 n l) where
  (e₁ e : transform_compatible n ℚ_[l])
  (h h' x E F : complex_coordinate_condition n ℚ_[l])
  t₀ : rational_transform_condition_1 n l
  ok : AffineRelationSystem L (exists_homogeneous_polynomial_over_algebra l) c (l ^ β) ∧ 0 < a
  ty : SelfAdjointLieProjection L c e h x E F B ∧ IntegralMatrixRealization L c h'
  norm_sq_mul_pow_le_sum_of_squares : (∀ y ∈ [h, h', x], Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ β) y) ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ β) e ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ β) e₁ ∧ has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ β) (t₀⁻¹ * t)
  cut : e₁ ∈ exists_common_valuation_denominator L ℚ_[l] ∧ e₁ * e₁ = e₁ ∧ e₁ * e = e ∧ e₁ *ᵥ x = x ∧ e₁ *ᵥ h' = 0
  tt : t ∈ G L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} ∧ (B → t = t₀) ∧ ∀ i, ∀ y ∈ wt L x i, t₀.1 *ᵥ y = (l : ℚ_[l]) ^ (a * i) • y
  ww : w ∈ G L ℚ_[l] ∧ w.1 * e = e ∧ ∀ k ∈ G L ℚ_[l], (k.1 * (1 - e₁) = 1 - e₁ → k ∈ projection_sum_smul_eq_self h → k ∈ smooth_mollifier_commutator_deriv_bound {δ.1}) ∧
    (k ∈ smooth_mollifier_commutator_deriv_bound {δ.1} → k ∈ projection_sum_smul_eq_self h ⊓ projection_sum_smul_eq_self h') ∧ (B → k ∈ smooth_mollifier_commutator_deriv_bound {w.1} ⊓ projection_sum_smul_eq_self h → k ∈ smooth_mollifier_commutator_deriv_bound {e})
variable {L} {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l} (d : LocalMatrixAlgebraData L l c a β B δ w t)
def LocalMatrixAlgebraData.K' : Subgroup (rational_transform_condition_1 n l) := prime_level_subgroup_1 L l ⊓ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h' (l ^ a)⁻¹
def LocalMatrixAlgebraData.P (C : ℕ) : Subgroup (rational_transform_condition_1 n l) := bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) (l ^ (C * β))⁻¹ ⊓ smooth_mollifier_commutator_deriv_bound {d.e, w.1} ⊓ projection_sum_smul_eq_self (d.x - d.e *ᵥ d.x) ⊓
  preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h (l ^ (a + C * β))⁻¹ ⊓ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h' (l ^ (a + C * β))⁻¹
variable (L)
structure Moc_103 (K' P : Subgroup (rational_transform_condition_1 n l)) (δ w t : rational_transform_condition_1 n l) (e : transform_compatible n ℚ_[l]) (m I J : ℕ) : Prop where
  norm_kronecker_eq_mul : K' ≤ prime_level_subgroup_1 L l ∧ P ≤ prime_level_subgroup_1 L l ∧ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) (l ^ m)⁻¹ ≤ K' ∧ t ∈ G L ℚ_[l] ∧ has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ m) t
  norm_bound_operator_action : ∃ 𝒱 : Finset (rational_transform_condition_1 n l ⧸ K'), 𝒱.card ≤ I ∧ (∀ k ∈ prime_level_subgroup_1 L l ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1}, ∀ o ∈ 𝒱, k • o ∈ 𝒱) ∧ ∀ k ∈ P,
    ∃ z ∈ G L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1}, ↑(z⁻¹ * k * t) ∈ 𝒱 ∧ ∃ g ∈ arithmetic_matrix_subgroup L ℚ_[l], z⁻¹ * g * k * t ∈ prime_level_subgroup_1 L l
  sp : ∃ 𝒮 : Finset (rational_transform_condition_1 n l), 𝒮.card = J ∧ ∀ k ∈ 𝒮, k ∈ P ∧ (∃ g ∈ arithmetic_matrix_subgroup L ℚ_[l], t⁻¹ * g * k * t ∈ K') ∧
    ∀ k' ∈ 𝒮, ∀ g ∈ G L ℚ_[l], g.1 * e = e → (k' * t)⁻¹ * g * (k * t) ∈ prime_level_subgroup_1 L l → k = k'
end
def tagged_matrix_family_condition (P : ℕ → ℕ → ∀ {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l},
    LocalMatrixAlgebraData L l c a β B δ w t → Prop) : Prop := ∀ c, ∃ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : LocalMatrixAlgebraData L l c a β B δ w t), P C C' d
def polynomial_method_hypothesis : Prop := tagged_matrix_family_condition fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ prime_level_subgroup_1 L l ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1}, ∃ u,
  PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def scalar_field_condition_1 : Prop := tagged_matrix_family_condition fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, Moc_103 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def polynomial_scalar_condition : Prop := tagged_matrix_family_condition fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ arithmetic_matrix_subgroup L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def scaled_polynomial_hypothesis : Prop := tagged_matrix_family_condition fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ prime_level_subgroup_1 L l → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ (C' * β)) (t⁻¹ * k * t)
def stabilizer_index_and_conjugate_bounds : Prop := tagged_matrix_family_condition fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} ⊓ MulAction.stabilizer (rational_transform_condition_1 n l) (↑(u * t) : rational_transform_condition_1 n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (prime_level_subgroup_1 L l).relIndex S ∧ ∀ s ∈ S, has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ (C' * β)) (t⁻¹ * s * t)
def local_subgroup_index_comparison_condition : Prop := tagged_matrix_family_condition fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, Moc_103 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def valuation_power_relation_over_basis : Prop := ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (δ w t : rational_transform_condition_1 n l) e (m : ℕ), t ∈ G L ℚ_[l] ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} →
  has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ m) t → (l = 3 → 0 < m) → Moc_103 L (prime_level_subgroup_1 L l) (bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) (l ^ (3 * m))⁻¹) δ w t e m 1 1
def tagged_matrix_inverse_separation_condition : Prop := tagged_matrix_family_condition fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (l ^ (4 * a + C' * β)) g ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 y →
      ∃ y' ∈ lo L d.h' 0, Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 ((k * t)⁻¹.1 *ᵥ y) → Ari_100 (exists_homogeneous_polynomial_over_algebra l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end finite_scale_index.finitary_prime_condition
