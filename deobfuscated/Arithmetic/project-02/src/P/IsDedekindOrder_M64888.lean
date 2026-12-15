import P.ExistsInvariantLeftIdentity_M08086
import P.MultiplicativeMajorantFamily_M02858
import P.FiniteBoundedIntMvPolynomials_M76511
import P.ValuationGrowthHypotheses_M52930
import P.FiniteSetWithZeroAndFinset_M01546
import P.ExistsGeometricBoundOfGenerators_M46347
import P.ApproximateRatioBound_M66983
import P.LeThreeMulOfTwoLeGenus_M88861

noncomputable section

set_option linter.unusedVariables false

namespace w_arith.ValuedFieldExtensions_5

open EffectiveForm_1

section
open Module NumberField MvPolynomial

def uniform_padic_ratio_approximation : Prop := ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → ℕ, SublatticeShiftAndTailConditions c ∧
  ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, primrec_homogeneous_vanishing_bound p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, primrec_homogeneous_vanishing_bound p ≤ c (Fintype.card ι, d, a, exi_112 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end

section
open Module NumberField SmoothCurve_1

def quadratic_presentation_height_bound : Prop := ∃ (c : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → ℝ), SublatticeShiftAndTailConditions c ∧ SublatticeShiftAndTailConditions c' ∧ ∀ g d : ℕ, 2 ≤ g → ∃ (n : ℕ) (A : ℝ),
  n = c (g, d) ∧ A = c' (g, d) ∧ ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) S, finrank ℚ F ≤ d →
    C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
      QuadraticAlgebraPresentation n z G ∧ bivariate_height_1 G ≤ bound S A A A

end

namespace valued_extension_condition
section
open Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

def ideal_norm_condition_1 : Prop := ∃ c : ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (algebraic_dependence_over_tower F + 1))

def prime_factorization_condition_1 : Prop := ∃ c : ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (algebraic_dependence_over_tower F + 1))

def ideal_norm_condition_22 : Prop := ∃ c : ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ 0 ≤ C ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + sum_sq_norm_inner_matrix_mul_vec_eq l) + algebraic_dependence_over_tower F + 1)

def bounded_extension_with_automorphism_lifts : Prop := ∃ c : ℕ × ℕ → ℕ, SublatticeShiftAndTailConditions c ∧
  ∀ d s : ℕ, ∃ D : ℕ, D = c (d, s) ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field, FieldPointFunctor F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E base_field), finrank ℚ E ≤ D ∧ GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E ∧
    (∀ i, GeneratedFunctionAlgebra E (b i)) ∧ ∀ γ : base_field ≃ₐ[F] base_field, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)

def ideal_factorization_condition_19 : Prop := ∃ c : ℕ → ℕ, SublatticeShiftAndTailConditions c ∧
  ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  (∀ q' ∈ Y, primrec_homogeneous_vanishing_bound q' ≤ c (primrec_homogeneous_vanishing_bound q)) ∧
  ∀ b : Fin n → base_field, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ prime_factors_at_chart b q' ≠ 0

def exceptional_place_sum_height_bound : Prop := ∃ c : ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field,
  FieldPointFunctor F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, UniformSectionFrameBounds v l → absolute_value_height_condition_1 v b

def prime_ideal_condition_41 : Prop := ∃ c : ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → base_field) (r : ℕ) (u : Fin r → Fin s → base_field) (η : ℝ), 0 ≤ η → FieldPointFunctor F b → EquivariantHeightBounds F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + algebraic_dependence_over_tower F + 1)

def fractional_ideal_condition_8 : Prop := ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → ℕ, SublatticeShiftAndTailConditions c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, primrec_homogeneous_vanishing_bound p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, primrec_homogeneous_vanishing_bound p ≤ c (d, s, a, exi_112 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), AdmissibleScale b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, has_negligible_height v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → ValuativeRankOneBounds w b u p

def ideal_class_condition_9 : Prop := ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → ℕ, SublatticeShiftAndTailConditions c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, primrec_homogeneous_vanishing_bound p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, primrec_homogeneous_vanishing_bound p ≤ c (d, s, a, exi_112 ε)) ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → base_field, FieldPointFunctor F b → ∃ (r : ℕ) (u : Fin r → Fin s → base_field), AdmissibleScale b u A Z ∧
      EquivariantHeightBounds F b u (ε * (ht b + 1))

def principal_ideal_condition : Prop := ∃ c : ℕ × ℕ × eval_translated_entry → ℕ, SublatticeShiftAndTailConditions c ∧
  ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  (∀ p ∈ P, ∀ j, primrec_homogeneous_vanishing_bound (p.2 j) ≤ c (d, s, exi_112 ε)) ∧
  number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field, FieldPointFunctor F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → base_field), polynomial_direction_condition_1 p.2 b u ∧ EquivariantHeightBounds F b u (ε * (ht b + 1))

end

section
open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

def ideal_extension_condition_7 : Prop := ∃ c' : ℕ × ℝ → eval_translated_entry, SublatticeShiftAndTailConditions c' ∧
  ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), A = (c' (N, α)).val ∧ ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)

def uniform_marked_node_evaluation_bound : Prop := ∃ c : ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N m : ℕ, 0 < m → ∃ A : ℝ, A = c (N, m) ∧ 0 ≤ A ∧ uniform_galois_plane_property fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame base_field K)
  (s : ℕ) (b : Fin s → base_field) (σ : base_field →+* ℂ), MarkedNodePair C Y b N → ∀ φ ∈ X.R m 0, embedding_order_condition C X σ m φ →
    ∀ Q : Place_1 base_field K, Q.finrank_le_sum_local_contributions 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A

def ideal_index_condition_4 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, A = c (N₀, m, N) ∧ uniform_galois_plane_property fun _ K _ _ _ _ _ _ C => number_field_descent fun E _ _ _ =>
  number_field_descent fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  GeneratedFunctionAlgebra E ≤ GeneratedFunctionAlgebra E' → MarkedNodePair C Y b N₀ → (∀ j, f j ∈ X.R m 0) → LocalBasisConditions C X m f γ γ' → ∃ l : AbsoluteValue base_field ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 Y.x) →
      Real.exp (l v) * frame_local_height v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (compact_chart_density_gluing γ γ' / finrank ℚ E - A) ≤ T.lie_word_functional_of_graph_condition l

def ideal_divisibility_condition_5 : Prop := ∃ c' : ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c' ∧
  ∀ d J : ℕ, ∃ A : ℝ, A = c' (d, J) ∧ 0 ≤ A ∧ uniform_galois_plane_property fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlaceParameters F) (X : Frame base_field K) (s r N g n₀ n₁ : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → exponent_vector_bound g J), MarkedNodePair C X b N →
  EquivariantHeightBounds F b u η → prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)) →
  ultrafilter_bounded F X b (homogeneous_elimination_estimate n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ wronskian_product_bound_condition C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    bounded_embedding_set g n₀ n₁ c q (A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, UniformSectionFrameBounds v l → ∀ k,
      ValuationOperatorBounds v X b n₀ n₁ (aeval_preserves_congruence e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        WronskianValuationBounds v X n₀ n₁ (aeval_preserves_congruence e (c k)) (up q) (κ l).ν (κ l).m 0

def ideal_product_condition : Prop := ∃ c' : ℕ × ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c' ∧
  ∀ d N₀ J : ℕ, ∃ A : ℝ, A = c' (d, N₀, J) ∧ 0 ≤ A ∧ uniform_galois_plane_property fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlaceParameters F) (X : Frame base_field K) (s r g n₀ n₁ : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), MarkedNodePair C X b N₀ → EquivariantHeightBounds F b u η → prime_matrix_condition_of_siegel_geometry base_field K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)) →
  ultrafilter_bounded F X b (homogeneous_elimination_estimate n₀ n₁) e N₀ B → (∀ l, rational_functional_bound C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    bounded_embedding_set g n₀ n₁ c q (A * (B + ht b + algebraic_dependence_over_tower F + 1)) ∧ ∀ (v : AbsoluteValue base_field ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * coordinate_pow_mem_of_homogeneous_system v b u r ≤ t * (R l * sum_sq_norm_inner_matrix_mul_vec_eq l + (2 * g - 2) * (P.exists_integral_tuple_nonvanishing l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : base_field) = 1 ∧ ∃ k, absolute_value_matrix_bound v X b n₀ n₁ (aeval_preserves_congruence e (c k)) (up q) J u
          (t * (R l * sum_sq_norm_inner_matrix_mul_vec_eq l + (2 * g - 2) * (P.exists_integral_tuple_nonvanishing l - Real.log (l N₀.factorial))))

def ideal_power_condition : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ), SublatticeShiftAndTailConditions c ∧ SublatticeShiftAndTailConditions c' ∧
  ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, A = c (g, d, N₀, J) ∧ 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, A' = c' (g, d, N₀, J, m) ∧
   uniform_galois_plane_property fun F K _ _ _ _ _ _ C =>
  number_field_descent fun E _ _ _ => ∀ (Y : Frame base_field K) (n₀ n₁ s r : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → finrank ℚ F ≤ d →
  prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → projective_point_field_condition C g n₀ n₁ N₀ Y b e A₀ →
  EquivariantHeightBounds F b u η → basis_approximation_condition g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, rational_functional_bound C Y g l J (R l)) →
  Submodule.span base_field (.range f) = Y.R m 0 → LocalBasisConditions C Y m f γ γ' → compact_chart_density_gluing γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + (2 * g - 2) * algebraic_dependence_over_tower F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + algebraic_dependence_over_tower F + 1))

end
end valued_extension_condition

section
open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition IsDedekindDomain
open scoped Classical

def dedekind_lattice_condition_4 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × eval_translated_entry → ℝ), SublatticeShiftAndTailConditions c ∧ SublatticeShiftAndTailConditions c₀ ∧ SublatticeShiftAndTailConditions c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n), prime_matrix_condition_of_siegel_geometry base_field K = g →
    ∃ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      projective_point_field_condition C g n₀ n₁ N₀ X b e A₀ ∧ ConePolynomialSystem X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' a : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (u : Fin r → Fin s → base_field), (∀ j, primrec_homogeneous_vanishing_bound (p j) ≤ a) →
        polynomial_direction_condition_1 p b u → ∀ ε > 0,
        basis_approximation_condition g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + c' (g, n, J, m, a, exi_112 ε))

def marked_node_frame_height_bounds : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × eval_translated_entry → ℝ), SublatticeShiftAndTailConditions c ∧ SublatticeShiftAndTailConditions c₀ ∧ SublatticeShiftAndTailConditions c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → 
  ∃ A : ℝ, A = c' (g, n, J, d, m, exi_112 ε) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]
    (C : GaloisEquivariantPlaneData F K n), finrank ℚ F ≤ d → prime_matrix_condition_of_siegel_geometry base_field K = g → ∃ (Y : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V : ℝ),
      MarkedNodePair C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ ConePolynomialSystem Y b g ((N₀ + 1) ^ 2) V ∧ number_field_descent fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → (∀ l, rational_functional_bound C Y g l J (R l)) →
          LinearIndependent base_field f → Submodule.span base_field (.range f) = Y.R m 0 → LocalBasisConditions C Y m f γ γ' →
            compact_chart_density_gluing γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + (2 * g - 2 + ε) * algebraic_dependence_over_tower F) / finrank ℚ F + ε * C.H) + A)

def curve_degree_difference_discriminant_bound : Prop := ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, A = c (g, d, m, exi_112 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve_1 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, valuation_threshold_condition C (l.valuation F).valuationSubring s ∧ weighted_product_le_of_bounds g s ≤ r l) →
    residue_degree_eq_finrank_of_surjective C m - residue_degree_eq_finrank_of_surjective C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

def uniform_curve_bound_4 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurve_1 F → ℝ → ℝ → Prop) : Prop :=
  ∃ c : ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧ ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, A = c (g, d, exi_112 ε) ∧
    ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def curve_height_threshold_and_difference_bound : Prop := uniform_curve_bound_4 fun g _ _ _ C _ e =>
  number_field_height_threshold C ((2 * g + 1) / (g - 1) * (residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1) + e) ∧
    4 * (g - 1) * residue_degree_eq_finrank_of_surjective C 1 ≤ g * (residue_degree_eq_finrank_of_surjective C 2 - residue_degree_eq_finrank_of_surjective C 1) + e

def ideal_extension_condition_6 : Prop := ∃ c : ℕ → ℕ, SublatticeShiftAndTailConditions c ∧ ∀ g, Data_1.AdmissibleScale.polynomial_degree_bound_6 g 7 17 (c g)

end

namespace ConePolynomialSystem
open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

def fractional_ideal_bound : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ uniform_place_condition_1 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue base_field ℝ), ∀ φ ∈ X.R w 0,
  WittCoordinateLift v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → WeightedAutomorphyFactor v b (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → WeightedAutomorphyFactor v b (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)) (w * i) 1 A)

def dedekind_extension_condition_72 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ uniform_place_condition_1 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  WittCoordinateLift (fun a => ‖χ (algebraMap base_field K a)‖) X b N w φ → quadruple_pair_condition (fun a => ‖χ (algebraMap base_field K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap base_field K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def dedekind_reduction_condition_3 : Prop := ∃ c' : eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c' ∧
  ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c' (exi_112 δ) ∧ ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def dedekind_integrality_condition_28 : Prop := ∃ c : ℕ × ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c (N₀, N, w, exi_112 δ) ∧ uniform_place_condition_1 N₀ N w fun K _ _ X _ b => ∀ (σ : base_field →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, WittCoordinateLift (fun a => ‖σ a‖) X b N w φ → quadruple_pair_condition (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → embedding_pair_size σ w ((q : base_field) • φ) X.x ≤ 1

def ideal_contraction_condition : Prop := ∃ c : ℕ → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ : ℕ, ∃ A : ℝ, A = c N₀ ∧ number_field_descent fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ quadruple_pair_condition v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def dedekind_model_condition : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ, A = c (N₀, N, w, r, exi_112 ε) ∧
  uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (f : Fin r → K),
  MarkedNodePair C X b N₀ → LinearIndependent base_field f → Submodule.span base_field (.range f) = X.R w 0 → ∃ Z : Finset base_field,
    number_field_descent fun E _ _ _ => GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), LocalBasisMatrices {y | C.cartier_image_condition E y} X w f γ γ' ∧
        T.lie_word_functional_of_graph_condition (fun v => -Real.log (weighted_coordinate_height v X b N w f)) ≤ compact_chart_density_gluing γ γ' + finrank ℚ E * (ε * ht b + A)

def dedekind_norm_condition_26 : Prop := ∃ c : ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c (N₀, g, exi_112 ε) ∧ frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n)
  (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V : ℝ), (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → MarkedNodePair P X b N₀ →
    ValuedFieldExtensions_5.ConePolynomialSystem X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ absolute_value_extension_estimate C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end ConePolynomialSystem

namespace wit_100
open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition

def weighted_sum_le_height_error : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × eval_translated_entry → ℝ), SublatticeShiftAndTailConditions c ∧ SublatticeShiftAndTailConditions c₀ ∧ SublatticeShiftAndTailConditions c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c' (g, n, exi_112 ε) ∧
   ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n), prime_matrix_condition_of_siegel_geometry base_field K = g →
  ∃ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V₁ V₂ : ℝ) (Z : Finset base_field), MarkedNodePair C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ FiniteSetWithZeroAndFinset X b (33 * N₀ ^ 2) 1 V₁ ∧ FiniteSetWithZeroAndFinset X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ number_field_descent fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → (∀ v ∈ S, complex_realization_condition g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def dedekind_extension_condition_59 : Prop := ∃ c : ℕ × ℕ → ℕ, SublatticeShiftAndTailConditions c ∧
  ∀ g N₀ : ℕ, ∃ M : ℕ, M = c (g, N₀) ∧ M ≠ 0 ∧ uniform_galois_plane_property fun _ K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s : ℕ)
  (b : Fin s → base_field) (v : AbsoluteValue base_field ℝ) (y : ℝ), MarkedNodePair C X b N₀ → IsNonarchimedean v → height_threshold g v X y →
    complex_realization_condition g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def dedekind_residue_condition_9 : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ, A = c (N₀, N, w, g, exi_112 ε) ∧
  ConePolynomialSystem.frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n) (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field)
    (V : ℝ), prime_matrix_condition_of_siegel_geometry base_field K = g → (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → MarkedNodePair P X b N₀ → FiniteSetWithZeroAndFinset X b N w V →
      finrank ℚ F * (V + A) ∈ absolute_value_extension_estimate C w ∧ ∀ h ∈ absolute_value_extension_estimate C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end wit_100

namespace Data_1
open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

def has_finite_residue_fields : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ × ℕ × ℕ → ℝ), SublatticeShiftAndTailConditions c ∧ SublatticeShiftAndTailConditions c₀ ∧
  ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), N = c (g, n, n₀, n₁) ∧ A = c₀ (g, n, n₀, n₁) ∧ 0 ≤ A ∧
  uniform_galois_plane_property n fun F K _ _ _ _ _ C => prime_matrix_condition_of_siegel_geometry base_field K = g → ∃ (L : ℕ) (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field)
    (e : ∀ w, Fin (dim g w) → K), FunctionFieldFrameBounds g n₀ n₁ N L C.z X b e ∧ projective_point_field_condition C g n₀ n₁ N X b e A

namespace AdmissibleScale

def is_dedekind_order : Prop := ∃ c : ℕ × ℝ × eval_translated_entry → ℝ, SublatticeShiftAndTailConditions c ∧
  ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  polynomial_degree_bound_6 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∀ a : ℕ, (∀ j, primrec_homogeneous_vanishing_bound (p j) ≤ a) →
  ∃ A₂ : ℝ, A₂ = c (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, exi_112 ε) ∧ uniform_galois_plane_property n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame base_field K)
    (b : Fin s → base_field) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → base_field) (f₁ : Fin g → K) Z V,
      FunctionFieldFrameBounds g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → frame_approximation_condition X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → polynomial_direction_condition_1 p b u →
        basis_approximation_condition g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end AdmissibleScale
end Data_1

end w_arith.ValuedFieldExtensions_5

namespace w_arith.EffectiveForm_1
open ValuedFieldExtensions_5 valued_extension_condition IntermediateFieldIndependence_2

def ideal_norm_of_absolute_value_extension : Prop := AbsoluteValueExtensionLaws → ideal_norm_condition_22
def ideal_generator_condition_1 : Prop := AbsoluteValueExtensionLaws → bounded_extension_with_automorphism_lifts
def exists_smooth_cover : Prop := ideal_factorization_condition_19
def number_field_ideal_condition_46 : Prop := AbsoluteValueExtensionLaws → bounded_extension_with_automorphism_lifts → exceptional_place_sum_height_bound
def dedekind_domain_condition_7 : Prop := AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses → exceptional_place_sum_height_bound → prime_ideal_condition_41
def dedekind_extension_condition_25 : Prop := ∀ G : ℕ → ℕ, Computable G → SmoothCenterResolutionWithNormalizedGap.theta_coordinate_bound G → uniform_padic_ratio_approximation
def ideal_lattice_condition : Prop := uniform_padic_ratio_approximation → fractional_ideal_condition_8
def ideal_height_condition_7 : Prop := AbsoluteValueExtensionLaws → bounded_extension_with_automorphism_lifts → fractional_ideal_condition_8 → ideal_class_condition_9
def principal_ideal_of_factorization_and_derivation : Prop := ideal_class_condition_9 → ideal_factorization_condition_19 → valued_extension_condition.uniform_derivation_property → principal_ideal_condition
def local_derivative_bound_1 : Prop := Val.EquivariantRadialContraction → valued_extension_condition.DifferentialExactnessHypotheses → global_absolute_value_condition → uniform_marked_node_evaluation_bound
def ideal_norm_condition_13 : Prop := AbsoluteValueExtensionLaws → ArchimedeanFormConditions → global_absolute_value_condition_5 → uniform_marked_node_evaluation_bound → ideal_index_condition_4
def finite_place_condition_38 : Prop := AbsoluteValueExtensionLaws → Val.EquivariantRadialContraction → valued_extension_condition.DifferentialExactnessHypotheses → height_comparison_condition_1 → finite_place_frame_bound → arithmetic_height_hypothesis → ideal_norm_condition_22 → ideal_divisibility_condition_5
def dedekind_arithmetic_condition_27 : Prop := AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses → exceptional_place_sum_height_bound → ideal_divisibility_condition_5 → ideal_product_condition
def dedekind_number_field_condition_8 : Prop := AbsoluteValueExtensionLaws → SpectralCoordinateHypotheses → valued_extension_condition.DifferentialExactnessHypotheses → absolute_value_condition_3 → conditional_map_complexity_bound → prime_ideal_condition_41 → ideal_index_condition_4 →
  ideal_product_condition → ideal_power_condition
def dedekind_height_condition_24 : Prop := AbsoluteValueExtensionLaws → valued_extension_condition.DifferentialExactnessHypotheses → principal_ideal_condition → ideal_power_condition → dedekind_lattice_condition_4 → marked_node_frame_height_bounds
def dedekind_fiber_condition : Prop := ConePolynomialSystem.ValuationGrowthHypotheses → ConePolynomialSystem.dedekind_integrality_condition_28
def ideal_support_condition_2 : Prop := ConePolynomialSystem.ValuationGrowthHypotheses → ConePolynomialSystem.dedekind_integrality_condition_28 → ConePolynomialSystem.dedekind_model_condition
def number_field_integrality_condition_30 : Prop := ConePolynomialSystem.ValuationGrowthHypotheses → ConePolynomialSystem.dedekind_model_condition → ConePolynomialSystem.dedekind_norm_condition_26
def prime_norm_condition_5 : Prop := ConePolynomialSystem.ValuationGrowthHypotheses → ConePolynomialSystem.arithmetic_place_condition_2 → number_field_ideal_condition_16 → ConePolynomialSystem.dedekind_norm_condition_26 → quadratic_presentation_height_bound →
  marked_node_frame_height_bounds → curve_degree_difference_discriminant_bound
def dedekind_extension_condition_65 : Prop := ConePolynomialSystem.ValuationGrowthHypotheses → wit_100.dedekind_extension_condition_59
def dedekind_integrality_condition_2 : Prop := ConePolynomialSystem.ValuationGrowthHypotheses → IntegralZeroSetBounds.EquivariantRadialContraction → uniform_marked_node_evaluation_bound → ConePolynomialSystem.dedekind_model_condition → wit_100.dedekind_residue_condition_9
def dedekind_ideal_condition_24 : Prop := ConePolynomialSystem.ValuationGrowthHypotheses → number_field_ideal_condition_16 → wit_100.frame_height_threshold_of_finite_place_index → quadratic_presentation_height_bound → wit_100.weighted_sum_le_height_error → wit_100.dedekind_extension_condition_59 → wit_100.dedekind_residue_condition_9 →
  curve_height_threshold_and_difference_bound
def dedekind_number_field_condition_51 : Prop := Loc.GrowthDualityHypotheses → ideal_extension_condition_6
def ideal_residue_condition_1 : Prop := ideal_extension_condition_6 → Data_1.IterateUpperBound → Data_1.has_finite_residue_fields → Data_1.AdmissibleScale.is_dedekind_order → dedekind_lattice_condition_4
def arithmetic_ideal_condition_3 : Prop := finite_support_and_local_vanishing → valuation_index_of_ramification_bound → curve_degree_difference_discriminant_bound → curve_height_threshold_and_difference_bound → residue_model_polynomial_vector_condition ∧ computable_curve_residue_degree_bounds ∧ computable_log_norm_sum_bound

end w_arith.EffectiveForm_1
