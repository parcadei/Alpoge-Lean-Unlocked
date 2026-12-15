module
public import P.PolynomialSizeBounds_M88090
public import P.ExistsSectionDerivativeMatrix_M69096
public import P.InjectiveCommutingContraction_M77983

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

def AbsoluteValueExtensionLaws : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : Place_1 F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : Place_1 F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.log_residue_norm ∧
    (w.bound N ≠ 1 → w.log_residue_norm ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : Place_1 F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : Place_1 F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : Place_1 F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : Place_1 F, Real.log (⨆ i, w.norm (x i))

open Classical in
def local_height_1 {F ι : Type} [Field F] [NumberField F] (w : Place_1 F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.log_residue_norm else 0

def rational_derivation_coordinate_condition_1 {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (aev_100 : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, rationals_and_tuple_mem_valuation_subring O t →
  ∃ u : Fin n → K, (∀ i, Alg_102 g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => aev_100 j (u i) / u i).det)

def valuation_error_condition_1 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  height_index_condition g P T → GeometricAuxiliaryHypotheses.admissible_multi_index P T → ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F),
    point_complexity_bound (e g (finrank ℚ F)) (P.x ∘ T) z → Exceptional_1 (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : Place_1 F → ℝ, ℓ.support.Finite → (∀ w : Place_1 F, ∃ u : Fin P.n → P.K, (∀ i, Alg_102 g (P.x ∘ T) (u i)) ∧
      P.der_117 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) +
        Real.log (w.bound (counting_profile_condition_factorial g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def number_field_local_bound_10 : Prop := valuation_error_condition_1 (faltings_coset_bound G) fun g d L => L + G (g + d)
def number_field_valuation_condition_13 : Prop := valuation_error_condition_1 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def number_field_valuation_condition_174 : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.Inv_100 g a → E.Inv_100 g b → (∀ O : ValuationSubring E.K, rationals_and_tuple_mem_valuation_subring O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint E.K F) (w : Place_1 F), point_complexity_bound (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (counting_profile_condition_factorial g)) → ∃ j, 1 ≤ w.bound (counting_profile_condition_factorial (G g)) * w.norm (z.val (b j))

def local_germ_bound_of_derivative_valuations : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  height_index_condition g P T → GeometricAuxiliaryHypotheses.admissible_multi_index P T → s ≤ g → (∀ j, Alg_102 g (P.x ∘ T) (t j)) → Alg_102 g (P.x ∘ T) b →
  rational_derivation_coordinate_condition_1 g (P.x ∘ T) P.aev_100 t b → ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F),
    point_complexity_bound (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (counting_profile_condition_factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, Alg_102 g (P.x ∘ T) (u i)) ∧ P.der_117 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.der_117 u))) + Real.log (w.bound (counting_profile_condition_factorial (G g)))

def number_field_valuation_condition_104 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  height_index_condition g P T → GeometricAuxiliaryHypotheses.admissible_multi_index P T → s ≤ g → (∀ j, Alg_102 g (P.x ∘ T) (t j)) → Alg_102 g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, rationals_and_tuple_mem_valuation_subring O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * exists_section_derivative_matrix P.aev_100 (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F),
    point_complexity_bound (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (counting_profile_condition_factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, Alg_102 (G g) (P.x ∘ T) (u i)) ∧ P.der_117 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + Real.log (w.bound (counting_profile_condition_factorial (G g)))

def germ_log_height_sum_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), height_index_condition g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, Alg_102 g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ Alg_102 g (P.x ∘ T) (a i)) →
  (∀ l, Alg_102 g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), rationals_and_tuple_mem_valuation_subring O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), point_complexity_bound (G g) (P.x ∘ T) z →
    Exceptional_1 (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : Place_1 F → Fin q,
      (∀ (w : Place_1 F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (counting_profile_condition_factorial g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : Place_1 F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)

def FieldTuple : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∈ (𝒜.U 0).1 → ∃ z : FieldValuedPoint V.K F,
    z.val = P.value_1 ∧ ∀ g, 𝒜.Pol_100 g → Exceptional_1 (G g) (P.value_1 ∘ 𝒜.τ) ∨ point_complexity_bound g 𝒜.τ z

def number_field_valuation_bound_7 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s)
  (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.CartierDivisor) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.Pol_100 g →
  (∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ) →
  K.regular_on_affine (𝒜.U i) κ → D.vojta_conjecture_for_places → 𝒜.IntegralMonicRelation g D i h → rational_derivation_coordinate_condition_1 (G g) 𝒜.τ aev_100 (𝒜.t i) (κ / φ * h)

def adapted_derivation_basis : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, Alg_102 g τ f) ∧
    ∃ aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, aev_100 b (τ a) = if a = b then 1 else 0

def height_bound_of_extension : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → arithmetic_period_condition G → number_field_valuation_condition_174 G'
def valuation_product_condition_2 : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G →
  (Moc_101.finite_log_bound_arithmetic_polynomial_condition G → number_field_local_bound_10 G') ∧ (GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2 G → number_field_valuation_condition_13 G')
def log_height_of_extension_laws : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → number_field_valuation_condition_174 G → local_germ_bound_of_derivative_valuations G'
def local_height_condition_28 : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_valuation_condition_174 G → number_field_valuation_condition_104 G'
def adapted_basis_valuation_height_bound : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_valuation_condition_174 G → Lang_1.prime_power_specialization_condition G →
  germ_log_height_sum_bound G'
def valuation_bound : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → FieldTuple G'
def is_integral_at_place : Prop := valuation_approximation_condition_4 → number_field_valuation_approximation → number_field_extension_condition_11 →
  ∀ G G', theta_locus_at 1 G G' → Pol_100.EquivariantRadialContraction G → number_field_valuation_bound_7 G'
def valuation_support_bound_1 : Prop := number_field_valuation_approximation → derivation_basis_of_differential_rank → FieldExtensionData.valuation_compatibility_with_absolute_values → adapted_derivation_basis
def valuation_growth_reduction : Prop := AbsoluteValueExtensionLaws → exists_valuation_center_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_valuation_condition_174 G →
  FieldTuple G → vojta_conjecture G'
def local_valuation_condition_7 : Prop := AbsoluteValueExtensionLaws → adapted_derivation_basis → number_field_valuation_approximation → number_field_extension_condition_11 → local_valuation_condition_3 →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → FieldTuple G → vojta_conjecture G → number_field_valuation_bound_7 G → local_germ_bound_of_derivative_valuations G →
    number_field_valuation_condition_104 G → germ_log_height_sum_bound G →
      (number_field_local_bound_10 G → vojta_bound_condition_2 G') ∧ (number_field_valuation_condition_13 G → vojta_height_condition G')

end w_arith.MonotoneChainCompleteness
