import P.DerivationEmbeddingInvariance_M29818
import P.MatrixBoundsOfEntrywiseApprox_M51070
import P.FgAdjoinAndIsTranscendenceBasis_M00686
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
set_option autoImplicit false

namespace UniformPoints_1.ValuationApproximation.C
open IntermediateField Set Submodule UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
open UniformBounds_1.RestrictedValuations.SiegelGeneratorStep (ReductionCompatible)
open Fintype (card)
open DynamicalSetting_1 (base_field)
section
variable {F R ι τ : Type} [Field F] [Field R] [Algebra F R] [Fintype ι] [Fintype τ] {V : Submodule F R}
theorem exists_uniform_valuation_bound_of_is_algebraic (o : 1 ∈ V) {a b : ℕ} (l : a ≤ b) : V ^ a ≤ V ^ b := pow_le_pow_right' (one_le.2 o) l
theorem compare_compatible_matrix_images (o : 1 ∈ V) {y : ι → R} (h : ∀ i, y i ∈ V) {p : ℕ} (α : ι → Fin p) : ∏ i, y i ^ (α i).1 ∈ V ^ (card ι * p) := by
  classical
  have : ∀ s : Finset ι, ∏ i ∈ s, y i ^ (α i).1 ∈ V ^ (s.card * p) := fun s => s.induction_on (by simp) fun a s n q => by
    rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, add_mul, one_mul, add_comm, pow_add]
    exact mul_mem_mul (exists_uniform_valuation_bound_of_is_algebraic o (α a).2.le (pow_mem_pow _ (h a) _)) q
  exact this _
theorem operator_relations_of_anticommutation [DecidableEq ι] [DecidableEq τ] {p s j : ℕ} (C : R →+ R) (Z : ι ⊕ τ → R) (gen : ∀ g, ∃ h : (ι ⊕ τ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, Z i ^ (α i).1)
    (lin : ∀ a b, C (a ^ p * b) = a * C b) {b : R} (one : C b = 1) {B Q G H : Submodule F R} (evr_100 : 1 ∈ B) (blm_100 : ∀ i, Z (.inl i) ∈ B) (v1 : 1 ∈ V) (v2 : ∀ i, Z (.inr i) ∈ V)
    {q η : R} (q0 : q ≠ 0) (eta_pos : η ≠ 0) (minpoly_eq_of_monic_irreducible : q ∈ Q) (h_mem_878 : η ∈ H) (le : Q * (B ^ (card ι * (2 * s)) * V ^ ((card τ + 2) * s)) ≤ G) (e : p = s * j + (s + 1)) (l : (card τ + 2) * (s + 1) ≤ p)
    {N : Set R} (h : ∀ g ∈ G ^ j * H, C g ∈ N) : ∃ c ≠ 0, c ∈ N ∧ ∀ i, Z (.inr i) * c ∈ N := by
  have frame_residual : q ^ j * η ≠ 0 := mul_ne_zero (pow_ne_zero _ q0) eta_pos
  obtain ⟨α, n⟩ : ∃ α : ι ⊕ τ → Fin p, C (q ^ j * η * ∏ i, Z i ^ (α i).1) ≠ 0 := by
    by_contra! z
    obtain ⟨c, k⟩ := gen (b / (q ^ j * η))
    rw [← mul_div_cancel₀ b frame_residual, k, Finset.mul_sum, map_sum, Finset.sum_eq_zero fun α _ => by rw [mul_left_comm, lin, z, mul_zero]] at one
    exact zero_ne_one one
  have k : ∀ x ∈ V, x * C (q ^ j * η * ∏ i, Z i ^ (α i).1) ∈ N := fun x m => by
    rw [← lin, Fintype.prod_sum_type, show ∀ a b c d e : R, a * (b * c * (d * e)) = b * (d * (e * a)) * c from fun _ _ _ _ _ => by ring]
    refine h _ (mul_mem_mul (pow_le_pow_left' le j ?_) h_mem_878)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    refine mul_mem_mul (pow_mem_pow _ minpoly_eq_of_monic_irreducible _) (mul_mem_mul (exists_uniform_valuation_bound_of_is_algebraic evr_100 ?_ (compare_compatible_matrix_images evr_100 blm_100 fun i => α (.inl i))) (exists_uniform_valuation_bound_of_is_algebraic v1 (a := card τ * p + p) ?_ ?_))
    · rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    · nlinarith
    · rw [pow_add]
      exact mul_mem_mul (compare_compatible_matrix_images v1 v2 fun i => α (.inr i)) (pow_mem_pow _ m _)
  exact ⟨_, n, one_mul (C _) ▸ k 1 v1, fun i => k _ (v2 i)⟩
theorem fg_adjoin_and_is_transcendence_basis (f : V.FG) (T : Finset R) : ∃ U : Submodule F R, U.FG ∧ ∀ h, h ∈ U ↔ h ∈ V ∧ ∀ y ∈ T, y * h ∈ V :=
  ⟨V ⊓ ⨅ y ∈ T, V.comap (LinearMap.mulLeft F y), f.of_le inf_le_left, fun h => by simp⟩
theorem proj_comp_smul_add (V : Submodule F R) : ∃ P : R →ₗ[F] R, ∀ x, P x = 0 ↔ x ∈ V := by
  obtain ⟨g, e⟩ := V.mkQ.exists_rightInverse_of_surjective V.range_mkQ
  exact ⟨g ∘ₗ V.mkQ, fun x => (map_eq_zero_iff g (Function.LeftInverse.injective (g := V.mkQ) (DFunLike.congr_fun e))).trans (Submodule.Quotient.mk_eq_zero V)⟩
theorem pow_le_restrict_scalars {k : Type} [Field k] [Algebra F k] [Algebra k R] [IsScalarTower F k R] {U : Submodule k R} (h : V ≤ U.restrictScalars F) (n : ℕ) : V ^ n ≤ (U ^ n).restrictScalars F := by
  induction n with
  | zero => exact (pow_zero V).trans_le (Submodule.one_le.2 (show 1 ∈ U ^ 0 from Submodule.one_le.1 (pow_zero U).ge))
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact mul_le.2 fun _ a _ b => mul_mem_mul (M := U ^ n) (N := U) (q a) (h b)
end
theorem ceil_div_identities {μ : ℕ} (h : 0 < μ) (x : ℕ) : x + 1 - (x + 1) ⌈/⌉ μ = x - x / μ := by
  rw [Nat.ceilDiv_eq_add_pred_div, show x + 1 + μ - 1 = x + μ by omega, Nat.add_div_right _ h, Nat.add_sub_add_right]
theorem product_space_complexity_bound {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - r * A / μ ≤ r * (A - A / μ) := by
  rw [Nat.mul_sub]
  exact Nat.sub_le_sub_left ((Nat.le_div_iff_mul_le h).2 (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))) _
theorem mul_sub_ceil_div_le {μ : ℕ} (h : 0 < μ) (r A : ℕ) : r * A - (r * A) ⌈/⌉ μ ≤ r * (A - A / μ) :=
  (Nat.sub_le_sub_left (by rw [Nat.ceilDiv_eq_add_pred_div]; exact Nat.div_le_div_right (by omega)) _).trans (product_space_complexity_bound h r A)
def map_sub_sum_zsmul (ι : Type) {σ τ : Type} {i : σ} (ε : {j // j ≠ i} ≃ τ) : {j : ι ⊕ σ // j ≠ .inr i} ≃ ι ⊕ τ where
  toFun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr b, h⟩ => .inr (ε ⟨b, fun e => h (congrArg _ e)⟩)
  invFun := Sum.elim (fun a => ⟨.inl a, Sum.inl_ne_inr⟩) fun b => ⟨.inr (ε.symm b).1, fun h => (ε.symm b).2 (Sum.inr_injective h)⟩
  left_inv := by rintro ⟨a | b, h⟩ <;> simp
  right_inv := by rintro (a | b) <;> simp

variable {k L S σ τ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {φ : O →+* S}
omit [Fintype σ] [DecidableEq σ] in
theorem exists_local_derivation_coordinates [IsLocalHom φ] (cs : ∀ c : k, ReductionCompatible φ (algebraMap k L c) (algebraMap k S c)) {Z : σ → L} {i : σ} (tb : IsTranscendenceBasis k Z) (v : O.valuation (Z i) < 1)
    {w : {j // j ≠ i} → S} (hw : ∀ j, ReductionCompatible φ (Z j.1) (w j)) (definable_formula_forall_of_reindex : AlgebraicIndependent k w) : is_valuation_minimal k O Z i := by
  refine ⟨tb, v, fun P P0 n => ?_⟩
  obtain ⟨Q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective fun j m => ⟨⟨j, fun e => n (e ▸ m)⟩, rfl⟩
  have r : ∀ Q : MvPolynomial {j // j ≠ i} k, ReductionCompatible φ (MvPolynomial.aeval (Z ∘ Subtype.val) Q) (MvPolynomial.aeval w Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; exact cs c
    | add _ _ a b => rw [map_add, map_add]; exact a.add b
    | mul_X _ j a => rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; exact a.mul (hw j)
  rw [MvPolynomial.aeval_rename]
  exact (r Q).val fun z => P0 (by rw [algebraicIndependent_iff.1 definable_formula_forall_of_reindex Q z, map_zero])
theorem exists_bounded_eval_multiple {E : σ → Derivation k L L} {U : ValuationSubring L} {π ϖ g : L} {n d r e A : ℕ} (un : siegel_uniformization_1 U ϖ) (h : EtaleSolution E U n (g * ϖ ^ d) 1) (l : d ≤ r * e) :
    EtaleSolution E U n (π ^ (r * A) * g) (U.valuation (π ^ A / ϖ ^ e) ^ r) := by
  obtain ⟨f, q⟩ := Nat.exists_eq_add_of_le l
  have := un.1
  rw [show π ^ (r * A) * g = (π ^ A / ϖ ^ e) ^ r * ϖ ^ f * (g * ϖ ^ d) by
    rw [div_pow, ← pow_mul' ϖ, q, pow_add, ← pow_mul']
    field_simp]
  refine h.smul ?_
  rw [mul_one, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_right' (pow_le_one' un.2.1.le _)
def IsTerm (φ : O →+* S) (π : L) (E : σ → Derivation k L L) (μ : ValuationSubring L → ℕ) (m : ℕ) (b : S) : Prop := ∃ g, ConvexEquivariantParametrization E μ m (fun _ => 1) g ∧ ReductionCompatible φ (π ^ m * g) b
def valuation_coordinate_condition : Prop := ∀ (L S σ ι τ : Type) [Field L] [Field S] [Algebra base_field L] [Algebra base_field S] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype τ] (O : ValuationSubring L) (φ : O →+* S)
  (i : σ) (u : σ → L) E (w : {j // j ≠ i} → S) (t : ι → S) (z : τ → S) (s : ℕ) (G : Submodule base_field L) (η : L) (q y : S), Function.Surjective φ → IsLocalHom φ →
  (∀ c : base_field, ReductionCompatible φ (algebraMap base_field L c) (algebraMap base_field S c)) → OrthogonalTripotentDecomposition (k := base_field) u E → is_valuation_minimal base_field O u i → siegel_uniformization_1 O (u i) → (∀ j, ReductionCompatible φ (u j.1) (w j)) →
  IsTranscendenceBasis base_field (Sum.elim t z) → 0 < s → G.FG → (∀ g ∈ G, g ∈ O) → q ≠ 0 → y ≠ 0 → ReductionCompatible φ (u i * η) y →
  (∀ x ∈ span base_field (insert 1 (range t)) ^ (card ι * (2 * s)) * span base_field (insert 1 (range z)) ^ ((card τ + 2) * s), ∃ g ∈ G, ReductionCompatible φ g (q * x)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), ∃ m, ReductionCompatible φ (u i * m) (h * p) ∧ ∀ U, DualDerivationBasis base_field U → ∀ a, ∀ β ≠ (0 : L), (∀ g ∈ G, EtaleSolution E U (s * a) g (U.valuation β ^ s)) →
      EtaleSolution E U ((s + 1) * a + 1) η (U.valuation β ^ (s + 1)) → EtaleSolution E U (a + 1) m (U.valuation β)

theorem reindex_complement_derivations (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (rel : UniformBounds_1.siegel_family_number_field_valuation_condition) (intermediate_valuation_condition_holds_4 : UniformBounds_1.intermediate_valuation_condition_7) (valuation_specialization_of_extension : valuation_coordinate_condition) [Algebra base_field k] [Fintype τ] [DecidableEq τ] {u : σ → L} {i : σ} {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S}
    (exists_injective_matrix_extension : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, ReductionCompatible φ (algebraMap k L c) (algebraMap k S c)) (f : OrthogonalTripotentDecomposition u E) (un : siegel_uniformization_1 O (u i)) (wed_100 : ∀ j, ReductionCompatible φ (u j.1) (v (ε j)))
    (bv : IsTranscendenceBasis k v) {μ : ValuationSubring L → ℕ} {z : τ → S} {g c : S} {a w m : ℕ} (m0 : 0 < m) (coordinate_bound_of_growth : extension_valuation_condition base_field k) (mu_ne_zero : μ O = 0) (μ1 : ∀ U ≠ O, 0 < μ U)
    (exists_common_pullback_ring : IsTranscendenceBasis k z) (symmetric_shear_conjugation : g ≠ 0) (c0 : c ≠ 0) (hw : ∀ j ≤ 1, ∃ c' ≠ 0, IsTerm φ (u i) E μ (w + j) c')
    (hc : ∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, IsTerm φ (u i) E μ (a + m * J) (c * (g ^ J * p))) :
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), IsTerm φ (u i) E μ ((card τ + 3) * m + 1) (h * p) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap base_field k).injective
  have scaled_det_eq_of_mem_span : ∀ {x x' b b'}, IsTerm φ (u i) E μ x b → IsTerm φ (u i) E μ x' b' → IsTerm φ (u i) E μ (x + x') (b * b') := fun ⟨g, p, r⟩ ⟨g', p', r'⟩ =>
    ⟨g * g', by simpa only [mul_one] using ((intermediate_valuation_condition_holds_4 k L f.fg σ u E f μ _ _).2.2 g p).1 _ _ g' p', by rw [pow_add, mul_mul_mul_comm]; exact r.mul r'⟩
  have pow : ∀ {x b}, IsTerm φ (u i) E μ x b → ∀ n, IsTerm φ (u i) E μ (n * x) (b ^ n) := fun h n => by
    induction n with
    | zero => exact ⟨1, fun U _ ϖ _ => by simpa using vanishing_of_opposite_linear_forms.2 (map_one U.valuation).le, by simpa using ReductionCompatible.tendsto_of_flat_valuation_transfer⟩
    | succ n q =>
      rw [add_mul, one_mul, pow_succ]
      exact scaled_det_eq_of_mem_span q h
  have exi_138 : ∀ x, w * w ≤ x → ∃ b ≠ 0, IsTerm φ (u i) E μ x b := fun x l => by
    obtain ⟨b, exi_122, p⟩ := hw 0 zero_le_one
    obtain ⟨b', h_loc_8465, p'⟩ := hw 1 le_rfl
    obtain ⟨α, β, rfl⟩ : ∃ α β, x = α * (w + 0) + β * (w + 1) := by
      rcases w.eq_zero_or_pos with rfl | wei_121
      · exact ⟨0, x, by simp⟩
      obtain ⟨α, e⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt x wei_121).le.trans ((Nat.le_div_iff_mul_le wei_121).2 l))
      refine ⟨α, x % w, (Nat.div_add_mod x w).symm.trans ?_⟩
      rw [e]
      ring
    exact ⟨_, mul_ne_zero (pow_ne_zero _ exi_122) (pow_ne_zero _ h_loc_8465), scaled_det_eq_of_mem_span (pow p α) (pow p' β)⟩
  let _ : Algebra base_field L := ((algebraMap k L).comp (algebraMap base_field k)).toAlgebra
  let _ : Algebra base_field S := ((algebraMap k S).comp (algebraMap base_field k)).toAlgebra
  have : IsScalarTower base_field k L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower base_field k S := .of_algebraMap_eq fun _ => rfl
  have cartier_operator_of_perfect_field : ∀ c : base_field, ReductionCompatible φ (algebraMap base_field L c) (algebraMap base_field S c) := fun c => cs _
  obtain ⟨ι, _, t, evaluate_at⟩ := UniformBounds_1.ValuedPolynomialExtensions_2.transcendence_under_algebraic_extension coordinate_bound_of_growth
  obtain ⟨D, specialize_bivariate_coeffs_2, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field L (coordinate_bound_of_growth.trans f.fg) _ _ (is_transcendence_basis_tower evaluate_at f.tb)).1
  have r := (rel base_field k L _ σ _ D E Function.Embedding.inr specialize_bivariate_coeffs_2 f (Sum.forall.2 ⟨fun i _ => ⟨_, rfl⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  have int_109 : ∀ j : {j : ι ⊕ σ // j ≠ .inr i}, ReductionCompatible φ (Sum.elim (algebraMap k L ∘ t) u j.1) ((Sum.elim (algebraMap k S ∘ t) v ∘ map_sub_sum_zsmul ι ε) j) := by
    rintro ⟨a | b, h⟩
    · exact cs _
    · exact wed_100 ⟨b, _⟩
  generalize hA : (card τ + 3) * m = A
  obtain ⟨s, hs⟩ : ∃ s, s = w * w + a + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, s * m = a + x := Nat.exists_eq_add_of_le (by nlinarith)
  obtain ⟨q, q0, hq⟩ := exi_138 x (by nlinarith)
  have exists_preimage_of_mem_degree_zero : 0 < A := hA ▸ Nat.mul_pos (Nat.succ_pos _) m0
  obtain ⟨y, frame_residual, η, hη, ry⟩ := exi_138 ((s + 1) * A + 1) (by nlinarith)
  obtain ⟨X, hX⟩ := ((fg_span (R := base_field) ((finite_range (algebraMap k S ∘ t)).insert 1)).pow (card ι * (2 * s))).mul ((fg_span (R := base_field) ((finite_range z).insert 1)).pow ((card τ + 2) * s))
  have : ∀ b : X, IsTerm φ (u i) E μ (s * A) (q * (c * g ^ ((card τ + 2) * s)) * b) := fun b => by
    have := scaled_det_eq_of_mem_span hq (hc ((card τ + 2) * s) b (mul_le (P := (span k (insert 1 (range z)) ^ ((card τ + 2) * s)).restrictScalars base_field).2 (fun _ p _ p' => by
      have := Submodule.mul_mem_mul ((restrictScalars_mem base_field _ _).1 (pow_le_restrict_scalars (F := base_field) (U := (1 : Submodule k S)) (span_le.2 (insert_subset
        (show (1 : S) ∈ (1 : Submodule k S) from Submodule.one_le.1 le_rfl) (range_subset_iff.2 fun j => Submodule.algebraMap_mem (t j)))) _ p))
        ((restrictScalars_mem base_field _ _).1 (pow_le_restrict_scalars (F := base_field) (U := span k (insert 1 (range z))) (span_le.2 (subset_span (R := k))) _ p'))
      rwa [one_pow, one_mul] at this) (hX.le (subset_span b.2))))
    rw [show x + (a + m * ((card τ + 2) * s)) = s * A by rw [← add_assoc, add_comm x, ← hx, ← hA]; ring] at this
    rwa [mul_assoc, mul_assoc]
  choose γ h1 h2 using this
  obtain ⟨h, h0, H⟩ := valuation_specialization_of_extension L S _ ι τ O φ (.inr i) _ D _ (algebraMap k S ∘ t) z s (span base_field (range fun b => u i ^ (s * A) * γ b)) (u i ^ ((s + 1) * A) * η) (q * (c * g ^ ((card τ + 2) * s))) y exists_injective_matrix_extension lo cartier_operator_of_perfect_field specialize_bivariate_coeffs_2
    (exists_local_derivation_coordinates cartier_operator_of_perfect_field specialize_bivariate_coeffs_2.tb un.2.1 int_109 ((is_transcendence_basis_tower evaluate_at bv).1.comp _ (map_sub_sum_zsmul ι ε).injective)) un int_109 (is_transcendence_basis_tower evaluate_at exists_common_pullback_ring) (by omega) (fg_span (finite_range _))
    (fun b p => (O.valuation_le_one_iff b).1 (vanishing_of_opposite_linear_forms.1 ((span_le (p := valuation_subspace D 0 1 base_field fun c => (cartier_operator_of_perfect_field c).1)).2 (range_subset_iff.2 fun b => vanishing_of_opposite_linear_forms.2 ((O.valuation_le_one_iff _).2 (h2 b).1)) p)))
    (mul_ne_zero q0 (mul_ne_zero c0 (pow_ne_zero _ symmetric_shear_conjugation))) frame_residual (by rwa [pow_succ', mul_assoc] at ry) fun b p => by
      rw [← hX] at p
      induction p using span_induction with
      | mem b p => exact ⟨_, subset_span ⟨⟨b, p⟩, rfl⟩, h2 ⟨b, p⟩⟩
      | zero => exact ⟨0, zero_mem _, O.zero_mem, (map_zero φ).trans (mul_zero _).symm⟩
      | add _ _ _ _ p p' =>
        obtain ⟨g, a, e⟩ := p
        obtain ⟨g', a', e'⟩ := p'
        exact ⟨g + g', add_mem a a', mul_add (R := S) _ _ _ ▸ e.add e'⟩
      | smul c _ _ p =>
        obtain ⟨g, a, e⟩ := p
        refine ⟨c • g, smul_mem _ c a, ?_⟩
        rw [mul_smul_comm, Algebra.smul_def, Algebra.smul_def]
        exact (cartier_operator_of_perfect_field c).mul e
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨n, weighted_product_pos_and_bound, l⟩ := H p mp
  have h_loc_21154 := un.1
  have e : u i ^ (A + 1) * (n / u i ^ A) = u i * n := by
    rw [pow_succ]
    field_simp
  refine ⟨n / u i ^ A, fun U d ϖ quotient_coord => ?_, e.symm ▸ weighted_product_pos_and_bound⟩
  by_cases o : U = O
  · subst o
    refine ⟨u, fun j => if h : j = i then h ▸ (U.valuation_le_one_iff _).1 un.2.1.le else (wed_100 ⟨j, h⟩).1, ?_⟩
    rw [show eval_complexity_bound E u = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, mu_ne_zero, ceilDiv_zero, Nat.sub_zero, mul_comm, map_mul, map_pow]
    refine (mul_le_mul' (pow_le_pow_left' (un.2.2 ϖ quotient_coord.2.1) _) le_rfl).trans ?_
    rw [← map_pow, ← map_mul, e]
    exact (U.valuation_le_one_iff _).2 weighted_product_pos_and_bound.1
  · have p0 := μ1 U o
    have h_ne_zero_720 : u i ^ A / ϖ ^ (A - A / μ U) ≠ 0 := div_ne_zero (pow_ne_zero _ h_loc_21154) (pow_ne_zero _ quotient_coord.1)
    have d' : DualDerivationBasis base_field U := d.exists_prime_le_of_derivative_det_not_mem
    have := (r U d _ _ _).1 (l U d' A _ h_ne_zero_720 (fun b p => (span_le (p := valuation_subspace D _ _ base_field d'.2)).2 (range_subset_iff.2 fun b =>
      (r U d _ _ _).2 (exists_bounded_eval_multiple quotient_coord (h1 b U d ϖ quotient_coord) (mul_sub_ceil_div_le p0 s A))) p) ((r U d _ _ _).2 (exists_bounded_eval_multiple quotient_coord (hη U d ϖ quotient_coord) ((ceil_div_identities p0 _).trans_le (product_space_complexity_bound p0 _ A)))))
    rw [ceil_div_identities p0, show n / u i ^ A * ϖ ^ (A - A / μ U) = (u i ^ A / ϖ ^ (A - A / μ U))⁻¹ * n by rw [inv_div]; ring]
    exact this.smul (by rw [← map_mul, inv_mul_cancel₀ h_ne_zero_720, map_one])
end UniformPoints_1.ValuationApproximation.C
