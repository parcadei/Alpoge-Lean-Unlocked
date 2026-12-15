import P.CompatiblePolynomialPresentation_M16327
import P.ExistsAuxiliaryOfOrbitApproximation_M55780
import P.SeparatingFormFamily_M56965

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100 NumberField IntermediateField

def extension_degree_bound (g k : ℕ) : ℕ := 16 * k * polynomial_level_bound g (16 * k)

def valuation_compatible_subalgebra (n : ℕ) (u : Alg_100) (v : Set Alg_100) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def algebraic_label_condition_1 (n : ℕ) {g : ℕ} (y : FiniteRelationWitnesses (Fin g) 8 → Alg_100) : Prop :=
  ∀ a b : FiniteRelationWitnesses (Fin g) 8, valuation_compatible_subalgebra n (y a) (y '' {b' | ∃ t, AdjointGeneratingTriple.up b' = AdjointGeneratingTriple.up b + 2 • t})

def place_action_condition (n : ℕ) (z : Alg_100) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Alg_100 →+* PadicAlgCl p) (γ : RingAut Alg_100),
  n < p → padic_automorphism_condition ι 1 γ → γ z = z

def algebraic_coefficient_condition {g N M s : ℕ} (w : FiniteRelationWitnesses (Fin g) s → FiniteRelationWitnesses (Fin g) N → Alg_100) : Prop := ∃ (e : Alg_100 →+* ℂ) (Ω : _) (κ : ℂ),
  Adj_101 Ω ∧ κ ≠ 0 ∧ ∀ l b, exi_109 N Ω (torsion_card_le_degree_pow M (AdjointGeneratingTriple.up l)) b = κ * e (w l b)

structure The_100 (g k m : ℕ) where
  classes : Set (FiniteRelationWitnesses (Fin g) k)
  table : FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k) → FiniteRelationWitnesses (Fin g) (16 * k) → Alg_100
  theta_coefficient : FiniteRelationWitnesses (Fin g) 8 → Alg_100
  value : Fin m → FiniteRelationWitnesses (Fin g) (16 * k * extension_degree_bound g k) → Alg_100
  origin : Fin m → Alg_100
  filtered_piece_le_homogeneous_image : List ((Fin (polynomial_level_bound g (16 * k)) → Fin m) → Alg_100)

namespace The_100
variable {g k m : ℕ} (c : The_100 g k m)

def invariant_moment_condition (b : FiniteRelationWitnesses (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (AdjointGeneratingTriple.up b).1 ⬝ᵥ (AdjointGeneratingTriple.up a).2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ (AdjointGeneratingTriple.up a).1

structure theta_value_entry_nonvanishing (K : Equ_100) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, AdjointGeneratingTriple.up a = 0
  finite_relations_of_dvd_level : algebraic_coefficient_condition (M := extension_degree_bound g k) c.table
  integral_solution_of_inverse_matrices : Submodule.span Alg_100 (Set.range c.value) = Submodule.span Alg_100 ((fun b l => c.table l b) '' {b | c.invariant_moment_condition b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔ v ∈ Submodule.span Alg_100 {Q | Q ∈ c.filtered_piece_le_homogeneous_image}
  exists_bounded_rational_representation : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∀ μ, Q μ ∈ K
  zero : ∀ l, AdjointGeneratingTriple.up l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', AdjointGeneratingTriple.up b' = (2 * k) • AdjointGeneratingTriple.up b → c.table l b' = c.theta_coefficient b
  eventual_prime_sum_estimate : algebraic_label_condition_1 n c.theta_coefficient
  aeval_unramified_of_derivations_eq_zero : ∀ l, ∀ a ∈ c.classes, ∀ t, AdjointGeneratingTriple.up l = (4 * extension_degree_bound g k) • (AdjointGeneratingTriple.up a + k • t) →
    ∀ i j, place_action_condition n (c.value i l / c.value j l)

def projective_point_field_condition (H : ℕ) : Prop := k + m + c.filtered_piece_le_homogeneous_image.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.filtered_piece_le_homogeneous_image, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def Isw_100 {K : Equ_100} (A : Abe_100 K) : Prop := ∃ ch : AffineRatioCover A.X (Fin m), ch.represents_in_ratio_cover (0 : TranslatedThresholdFamily A).derivation_compatibility_of_realizations c.origin ∧
  ∀ y : Fin m → Alg_100, (∃ P : TranslatedThresholdFamily A, ch.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) ↔ y ≠ 0 ∧ ∀ Q ∈ c.filtered_piece_le_homogeneous_image, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end The_100

def bombieri_lang_growth_condition_1 : Prop := ∀ g k m (c : The_100 g k m) (K : Equ_100) [NumberField K] n, 2 ≤ n → c.theta_value_entry_nonvanishing K n →
  ∃ A : Abe_100 K, abelian_variety_bound g n A ∧ c.Isw_100 A

def effective_subfield_condition (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : Equ_100) [NumberField K] n (A : Abe_100 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → abelian_variety_bound (β n) n A →
    ∃ k m, ∃ c : The_100 (dim A) k m, c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (H n) ∧ c.Isw_100 A

def algebraic_coding_condition : Prop := ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition → ∃ R : (Alg_100 × ℕ) × ℕ × ℕ → List intermediate_field_type,
  Computable R ∧ ∀ α n g H, (∀ x ∈ R ((α, n), g, H), ∃ k m, ∃ c : The_100 g k m, c.theta_value_entry_nonvanishing ℚ⟮α⟯ n ∧
    ∀ A : Abe_100 ℚ⟮α⟯, c.Isw_100 A → CompatiblePolynomialPresentation x A) ∧ ∀ k m (c : The_100 g k m), c.theta_value_entry_nonvanishing ℚ⟮α⟯ n → c.projective_point_field_condition H →
      ∃ x ∈ R ((α, n), g, H), ∀ A : Abe_100 ℚ⟮α⟯, c.Isw_100 A → CompatiblePolynomialPresentation x A

def number_field_extension_condition_59 : Prop := ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (e : Alg_100 →+* ℂ) g (F : Com_100 A e g) Ω k n
  (y : FiniteRelationWitnesses (Fin g) 8 → Alg_100), 2 ≤ n → k ≠ 0 → lattice_matrix_condition F.exp.ker Ω k → is_etale_polynomial_presentation e y (theta_coefficient 8 Ω) →
  (abelian_variety_bound g n A ↔ algebraic_label_condition_1 n y ∧ ∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w) (s : compatible_group_actions K) (P : TranslatedThresholdFamily A), n < E.p →
    padic_automorphism_condition E.e 1 s.1 → 4 • P = 0 → s • P = P)

def number_field_intermediate_condition_5 : Prop := ∀ (K : Equ_100) [NumberField K] (e : Alg_100 →+* ℂ) (g m : ℕ) (f : (Fin g → ℂ) → Fin m → ℂ) Λ,
  Pro_100 f Λ → (∀ σ : Eff_100.bou_100 (e '' K), (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') →
  ∃ (A : Abe_100 K) (F : Com_100 A e g) (c : AffineRatioCover A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
    (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, is_etale_polynomial_presentation e y (f z) → ∃ P, WittCoordinateLift.map A e rfl P = F.exp (T z)) ∧
      (∀ (P : TranslatedThresholdFamily A) y z, WittCoordinateLift.map A e rfl P = F.exp (T z) → (c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y ↔ is_etale_polynomial_presentation e y (f z))) ∧
      ∀ (P : TranslatedThresholdFamily A) (y : Fin m → Alg_100) (s : compatible_group_actions K), c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y →
        (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j)

def lattice_theta_function_mem_span : Prop := ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : SeparatingFormFamily g k C Γ) F, X.LatticeThetaFunction F →
  F ∈ Submodule.span ℂ (Set.range X.base_estimate_of_norm_transform)

def intermediate_number_field_condition_1 : Prop := ∀ (L : Equ_100) [NumberField L] (n : ℕ),
  (∀ z ∈ L, place_action_condition n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

def relation_index_1 {g r : ℕ} (b : FiniteRelationWitnesses (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

noncomputable def smul_one_add_smul_apply (t : ℕ) (w : List Alg_100) (i : Fin t) : Alg_100 := w.getD i 0

structure DecidableAlgebraicTables [Primcodable Alg_100] : Prop where
  table : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List Alg_100) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧ x.1.2.1 ∣ x.1.2.2 ∧
    algebraic_coefficient_condition (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (relation_index_1 l) []).getD (relation_index_1 b) 0
  exists_center_of_affine_open : ComputablePred fun x : ℕ × Alg_100 × List Alg_100 => valuation_compatible_subalgebra x.1 x.2.1 {z | z ∈ x.2.2}
  aeval_unramified_of_derivations_eq_zero : ComputablePred fun x : ℕ × Alg_100 => place_action_condition x.1 x.2
  exists_marked_curve_family : ComputablePred fun x : Alg_100 × Alg_100 => x.2 ∈ ℚ⟮x.1⟯
  span : ComputablePred fun x : ℕ × List Alg_100 × List (List Alg_100) =>
    smul_one_add_smul_apply x.1 x.2.1 ∈ Submodule.span Alg_100 (smul_one_add_smul_apply x.1 '' {r | r ∈ x.2.2})
  kernel : ComputablePred fun x : ℕ × List (List Alg_100) × List (List Alg_100) => ∀ v : Fin x.1 → Alg_100,
    (∀ r ∈ x.2.1, v ⬝ᵥ smul_one_add_smul_apply x.1 r = 0) ↔ v ∈ Submodule.span Alg_100 (smul_one_add_smul_apply x.1 '' {r | r ∈ x.2.2})

end NumberFieldEmbeddings_1
