import P.ExplicitInequalities_M78682

noncomputable section

namespace w_arith.ExtensionMatrices

open AbcStatement_1 NumberField Height MvPolynomial Module Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound
open w_arith.V.weighted_order_bound.Moc_101 w_arith.V.EffectiveHeightBounds
open Fintype (card)

def exists_geometric_bound_of_generators (X : AnalyticLocalSection) : Fin (X.m + X.s) → X.K := X.y ∘ finSumFinEquiv.symm

structure LocalDerivationBasis (X : AnalyticLocalSection) where
  aev_100 : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K)
  basis : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (exists_geometric_bound_of_generators X)
  fg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG
  top_fg : (⊤ : IntermediateField ℚ X.K).FG
  dual : ∀ i j, aev_100 i (exists_geometric_bound_of_generators X j) = if i = j then 1 else 0
  vertical : ∀ a, aev_100 (Fin.natAdd X.m a) = X.D a

abbrev LocalDerivationBasis.exists_chart_for_parameter_fiber {X : AnalyticLocalSection} (A : LocalDerivationBasis X) : AnalyticLocalSection where
  K := X.K
  κ := ⊥
  local_field_condition_5 := IntermediateField.fg_bot
  fg := A.fg
  s := X.m + X.s
  T := exists_geometric_bound_of_generators X
  basis := A.basis
  D := A.aev_100
  vertical i x hx := by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact (A.aev_100 i).map_algebraMap q
  dual := A.dual
  γ := Empty
  ι := X.γ ⊕ X.ι
  c := Empty.elim
  w := Sum.elim X.c X.w
  m := 0
  j := Fin.elim0
  z := X.z
  isLocal := X.isLocal
  mem := ⟨fun k => k.elim, Sum.rec X.mem.1 X.mem.2.1, fun i => by
    unfold exists_geometric_bound_of_generators
    rcases h : finSumFinEquiv.symm i with k | a
    · simpa [h, AnalyticLocalSection.y] using X.mem.1 (X.j k)
    · simpa [h, AnalyticLocalSection.y] using X.mem.2.2 a⟩

def exists_bounded_local_derivation_basis : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ), X.Pol_100 g → ∃ A : LocalDerivationBasis X, A.exists_chart_for_parameter_fiber.Pol_100 (2 * g) ∧
  IsTranscendenceBasis ℚ X.y ∧ ∀ (R : Type) [CommRing R] (φ : X.K → R) (e : ℕ),
    (Exceptional_1 e (φ ∘ A.exists_chart_for_parameter_fiber.y) ↔ Exceptional_1 e (φ ∘ X.y)) ∧
      ∀ f, Alg_102 e (φ ∘ A.exists_chart_for_parameter_fiber.y) f ↔ Alg_102 e (φ ∘ X.y) f

def number_field_tower_condition : Prop := ∀ (F : Type) [Field F] (m s : ℕ) (k : Fin m) (d : Fin m → F)
  (M : Matrix (Fin (m + s)) (Fin (m + s)) F) (c : Fin s → F),
  (∀ i ≠ k, ∀ r, M r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0) →
  (∀ b, M (Fin.castAdd s k) (Fin.natAdd m b) + ∑ a, c a * M (Fin.natAdd m a) (Fin.natAdd m b) = 0) →
    M.det = (∏ i ∈ Finset.univ.erase k, d i) * (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det *
      (M (Fin.castAdd s k) (Fin.castAdd s k) + ∑ a, c a * M (Fin.natAdd m a) (Fin.castAdd s k))

def embedding_approximation : Prop := ∀ (Φ κ τ : Type) [Fintype Φ] [Fintype κ] [Fintype τ] (E : Finset Nat.Primes) (Λ : ℝ)
  (f : Φ → ℚ) (m : Φ → τ → ℚ) (h : Φ → κ → ℚ), rational_prime_weight_bound E Λ f m →
  (∀ k w, ∃ c : τ → ℚ, ∀ φ, rational_place_norm w (h φ k + ∑ a, c a * m φ a) ≤ bound Λ w) →
    ∃ c : κ → τ → ℚ, rational_prime_weight_bound E (Λ + card τ) f fun φ => Sum.elim (fun k => h φ k + ∑ a, c k a * m φ a) (m φ)

def subextension_degree_bound : Prop := ∀ (F ι Φ τ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype Φ] [Fintype τ] (N : ℕ)
  (E : Finset Nat.Primes) (Λ : ℝ) (x : ι → F) (ℓ : ι → τ → F) (f : Φ → ℚ) (m : Φ → τ → ℚ) (e : Matrix τ τ ℚ), 0 < N →
  (∀ l, x l ≠ 0) → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → (rational_prime_weight_bound E Λ f fun φ => e *ᵥ m φ) →
  (∀ l, weighted_moment_condition N (x l) (ℓ l) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    projective_point_field_condition (Λ + 2 * N + card Φ) x fun a l => N * ∑ b, (e a b : F) * (x l * ℓ l b)

def placewise_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  ∃ π : F, w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹

variable (G : ℕ → ℕ)

def small_row_combination : Prop := ∀ (X : AnalyticLocalSection) (A : LocalDerivationBasis X) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.ArithmeticScaleConditions g (G g) J →
  X.PrimePowerFiberScaling g Φ → ∀ k : Fin X.m, ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
    rational_place_norm w (t * X.row A.aev_100 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w

def subfield_condition_1 : Prop := ∀ (X : AnalyticLocalSection) (A : LocalDerivationBasis X) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  X.Wro_100 G g J → subgroup_growth_condition g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ, e.det ≠ 0 ∧
    rational_prime_weight_bound E (paired_integrals_eq_diagonal E + J / (g + 1)) (fun f : Φ => X.z.val f) fun f : Φ => e *ᵥ X.row A.aev_100 f

def specialized_derivation_monomial_condition : Prop := ∀ (E : FinitelyIndexedField) [DecidableEq E.τ] (g : ℕ) (ι F : Type) [Fintype ι] [Field F] (x : ι → E.K)
  (D : E.τ → Derivation ℚ E.K E.K) (z : FieldValuedPoint E.K F), IsTranscendenceBasis ℚ E.y →
  (∀ i j, D i (E.y j) = if i = j then 1 else 0) → E.Inv_100 g x → point_complexity_bound (G g) E.y z →
    (∀ a l, z.val (D a (x l) / x l) = z.val (D a (x l)) / z.val (x l)) ∧
    (∀ a, augmented_coordinate_pair_condition g (z.val ∘ x) fun l => z.val (D a (x l))) ∧
      IntegralSubsetMonomials g (G g) (z.val ∘ x) fun a l => z.val (D a (x l))

def subfield_condition : Prop := ∀ (X : AnalyticLocalSection) (g : ℕ) (J : ℝ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F)
  (α : ι → Fin (finrank ℚ F + 1) → X.ι), X.Wro_100 G g J → card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) →
  (∀ l k, X.z.val (X.w (α l k)) = (minpoly ℚ (x l)).coeff k) → field_tuple_bound g (G g) (J / (g + 1)) x

def exceptional_height_comparison : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
  (finrank ℚ F ≤ g → ht x ≤ g → Exceptional_1 (G g) fun _ : Fin 1 => x) ∧
    ((Exceptional_1 g fun _ : Fin 1 => x) → ht x ≤ G g)

def number_field_estimate : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (a : F), finrank ℚ F ≤ g → a ≠ 0 → a ≠ 1 →
  logHeight₁ a ≤ (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), AffineRatioCover.log_residue_norm w) + Real.log |(discr F : ℝ)| +
    logHeight₁ a / (g + 1) + G g

def number_field_extension_condition_132 : Prop := number_field_arithmetic_condition_7 → FieldExtensionData.absolute_value_valuation_condition_1 → directional_derivative_nonneg_criterion.arithmetic_field_extension_condition → exists_bounded_local_derivation_basis
def arithmetic_comparison_condition_1 : Prop := tower_local_absolute_value_condition → subextension_degree_bound
def number_field_comparison_condition_1 : Prop := number_field_tower_condition → weighted_order_bound.is_surjective_mod_prime.AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G →
  number_field_condition_22 G → small_row_combination G'
def arithmetic_subfield_condition : Prop := wronskian_product_bounds_transfer → EffectiveHeightBounds.is_surjective_mod_prime.logarithmic_sum_condition → embedding_approximation → ∀ G G', Lift G G' →
  ded_100 G → small_row_combination G → EffectiveHeightBounds.Moc_101.number_field_polynomial_log_condition G → subfield_condition_1 G'
def number_field_embedding_condition_7 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  Pol_100.linear_system_solution_quot_size_bound G → specialized_derivation_monomial_condition G'
def number_field_extension_condition_94 : Prop := wronskian_product_bounds_transfer → exists_bounded_local_derivation_basis → subextension_degree_bound → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G →
  EffectiveHeightBounds.Moc_101.number_field_polynomial_log_estimate G → HeightTransfer_1.number_field_norm_property G → subfield_condition_1 G → specialized_derivation_monomial_condition G → subfield_condition G'
def arithmetic_extension_condition_14 : Prop := EffectiveHeightBounds.Moc_101.minpoly_coeff_height_bound_1 → ∀ G G', Lift G G' → Lang_1.specialized_root_height_bound G → exceptional_height_comparison G'
def field_extension_conditions_of_valuation : Prop := exponential_integrability_inequality.exists_section_with_wronskian_product_bounds → EffectiveHeightBounds.Moc_101.minpoly_coeff_height_bound_1 → ∀ G H G', Num_100 G → (∀ b, G b ≤ H b) →
  Lift H G' → arithmetic_polynomial_condition G H → subfield_condition G → exceptional_height_comparison H → absolute_value_condition_13 G'
def relative_field_bound_2 : Prop := tower_local_absolute_value_condition → ∀ G G', Lift G G' → exceptional_height_comparison G → absolute_value_condition_13 G → number_field_local_estimate_2 G'
def arithmetic_scheme_condition_reduction : Prop := tower_local_absolute_value_condition → ∀ G G', Lift G G' → quot_of_size_height_bound G → number_field_local_estimate_2 G → height_comparison_property G'
def abs_valuation_compat_of_radial_contraction : Prop := tower_local_absolute_value_condition → placewise_absolute_value_bound → ∀ G, absolute_value_condition_13 G → absolute_value_extension_bound G
def arithmetic_extension_condition_5 : Prop := ∀ G G', Lift G G' → number_field_local_estimate_2 G → number_field_estimate G'

structure ModelLiftingPrinciples : Prop where
  absolute : number_field_extension_condition_132
  det_eq_schur_complement_of_one : number_field_tower_condition
  prime_norm_data : embedding_approximation
  representation_label_data : arithmetic_comparison_condition_1
  placewise_absolute_value_bound_holds_1 : placewise_absolute_value_bound
  lifts : number_field_comparison_condition_1
  pole : arithmetic_subfield_condition
  witt_coordinate_matrix_lift_1 : number_field_embedding_condition_7
  deep : number_field_extension_condition_94
  low : arithmetic_extension_condition_14
  prime_absolute_value_condition_1 : field_extension_conditions_of_valuation
  tautological : relative_field_bound_2
  number_field_geometry_1 : arithmetic_scheme_condition_reduction
  tensor : abs_valuation_compat_of_radial_contraction

theorem degree_height_condition_mono {G : ℕ → ℕ} (s : ModelLiftingPrinciples) (k : WittHomogeneityHypotheses) (l : PolynomialLiftingPrinciples) (g : AdjoinHeightConditions) (h₀ : Num_100 G)
    (growth_duality_hypotheses_of_size_bounds : StableLiftFamily G LocalLiftingHypotheses) : StableLiftFamily (jump_1^[4] G) fun H =>
      absolute_value_condition_13 H ∧ number_field_local_estimate_2 H ∧ height_comparison_property H ∧ absolute_value_extension_bound H := by
  have t : StableLiftFamily G^[99 ^ 0] LocalLiftingHypotheses := growth_duality_hypotheses_of_size_bounds
  have h₁ := h₀.jump_1
  have h₃ := h₁.jump_1.jump_1
  have li := h₀.stable_lift_family_succ 0 fun _ h => s.lifts s.det_eq_schur_complement_of_one k.exists_finsupp_finite_place_exponents _ _ h (t.at h₀ 0).exists_curve_derivation_bound.1.1 (t.at h₀ 0).exists_curve_derivation_bound.2.1
    (t.at h₀ 0).exists_curve_derivation_bound.1.2.2.2.2.2.1
  have ta := h₀.stable_lift_family_succ 0 fun _ h => s.witt_coordinate_matrix_lift_1 k.projection_mul_transport_absorb k.ext _ _ h (t.at h₀ 0).exists_curve_derivation_bound.1.1 (t.at h₀ 0).exists_curve_derivation_bound.1.2.1
  have lo := h₀.stable_lift_family_succ 0 fun _ h => s.low g.minpoly _ _ h (t.at h₀ 0).weak.finite_tuple_height
  have chart_linear_comp_eq_transition := h₀.stable_lift_family_succ 1 fun _ h => s.pole l.mono l.level s.prime_norm_data _ _ h (t.at h₀ 1).exists_curve_derivation_bound.2.1 (li.at h₀ 1)
    (t.at h₀ 1).pole
  have de := h₀.stable_lift_family_succ 2 fun _ h => s.deep l.mono (s.absolute k.dual k.ext k.expansion) (s.representation_label_data k.above) _ _ h
    (t.at h₀ 2).exists_curve_derivation_bound.1.1 (t.at h₀ 2).exists_curve_derivation_bound.2.1 (t.at h₀ 2).exists_curve_derivation_bound.2.2.2.2.2.2.2.2.2.2.2.2.1
    (t.at h₀ 2).exists_curve_derivation_bound.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (chart_linear_comp_eq_transition.at h₀ 2) (ta.at h₀ 2)
  replace lo := ((lo.next h₀).next h₁).next h₁.jump_1
  have t₃ := ((t.next h₀).next h₁).next h₁.jump_1
  have d := h₃.stable_lift_family_succ 0 fun _ h => s.prime_absolute_value_condition_1 g.base g.minpoly _ _ _ h₁
    (fun b => (h₁.le_jump_of_two_iterate_bounds b).trans (h₁.jump_1.le_jump_of_two_iterate_bounds b)) h (((t.next h₀).at h₁ 0).adjoin h₁ _ fun _ => le_rfl)
    ((de.next h₀).at h₁ 0) (lo.at h₃ 0)
  have u := h₃.stable_lift_family_succ 1 fun _ h => s.tautological k.above _ _ h (lo.at h₃ 1) (d.at h₃ 1)
  have c := h₃.stable_lift_family_succ 2 fun _ h => s.number_field_geometry_1 k.above _ _ h (t₃.at h₃ 2).exists_curve_derivation_bound.1.2.2.1 (u.at h₃ 2)
  exact fun H le => ⟨(d.next h₃) H le, (u.next h₃) H le, (c.next h₃) H le,
    s.tensor k.above s.placewise_absolute_value_bound_holds_1 _ ((d.next h₃) H le)⟩

theorem explicit_inequalities_of_lifting (s : ModelLiftingPrinciples) (k : WittHomogeneityHypotheses) (l : PolynomialLiftingPrinciples) (g : AdjoinHeightConditions) (j : bombieri_lang_height_conjecture) (e : computable_field_condition_1) :
    ExplicitInequalities_1 :=
  have c : ∀ G : ℕ → ℕ, Computable G → Computable (jump_1^[4] G) := fun _ h => j _ (j _ (j _ (j _ h)))
  ⟨c _ e.2.1, degree_height_condition_mono s k l g e.1 e.2.2 const fun _ => Nat.le_refl _⟩

end w_arith.ExtensionMatrices
