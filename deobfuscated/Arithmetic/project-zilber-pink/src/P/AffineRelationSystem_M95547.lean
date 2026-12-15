import P.ArithmeticCompatibilityOfThreeComparis_M54078
import P.IsTranscendenceBasisSumElim_M41711
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open Matrix Complex SiegelGeometry Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

def augmented_inverse_family {C A : Type} [Inv A] (ζ : A) (u p q : C → A) : Option (Fin 4 × C) → A :=
  fun o => o.elim ζ fun i => ![u, fun c => (u c)⁻¹, p, q] i.1 i.2
theorem augmented_inverse_family_property {C A : Type} [Inv A] {ζ : A} {u p q : C → A} (P : A → Prop) (a : P ζ) (b : ∀ c, P (u c) ∧ P (u c)⁻¹)
    (c : ∀ c, P (p c)) (d : ∀ c, P (q c)) (i) : P (augmented_inverse_family ζ u p q i) := by
  rcases i with _ | ⟨i, e⟩
  · exact a
  · fin_cases i
    exacts [(b e).1, (b e).2, c e, d e]
theorem map_augmented_inverse_family {C A B : Type} [Inv A] [Inv B] (f : A → B) (h : ∀ x, f x⁻¹ = (f x)⁻¹) (ζ : A) (u p q : C → A) :
    (fun i => f (augmented_inverse_family ζ u p q i)) = augmented_inverse_family (f ζ) (fun c => f (u c)) (fun c => f (p c)) fun c => f (q c) := by
  funext i
  rcases i with _ | ⟨i, e⟩
  · rfl
  · fin_cases i
    exacts [rfl, h _, rfl, rfl]

theorem GermExpressionBound.one' {k ν C : Type} [Field k] [Fintype C] [Nonempty C] {v : AbsoluteValue k ℝ} {ρ : ℕ} {row : ν → Fin ρ → k}
    {wt : ν → ℝ} {Q : Set ν} {b : ℝ} {r : Fin ρ → k} (h0 : 0 ≤ b) (h : ∃ j, j ∈ Q ∧ r = row j ∧ wt j ≤ b) :
    GermExpressionBound v row wt Q C b r := by
  obtain ⟨j, a, rfl, c⟩ := h
  exact GermExpressionBound.tendsto_of_flat_valuation_transfer (Classical.arbitrary C) a c h0

structure ModularDivisibilityData (S : NumberFieldUltrafilterData) (O C X : Type) where
  k₀ : Subfield S.G
  x : O → C → arithmetic_compatibility_of_three_comparisons S
  l : X → arithmetic_compatibility_of_three_comparisons S
  e : X → O → ℤ
  c₀ : O → C
  ζ : arithmetic_compatibility_of_three_comparisons S
  u : C → arithmetic_compatibility_of_three_comparisons S
  A : O → C → C → arithmetic_compatibility_of_three_comparisons S
  W : C → MvPolynomial (Option (Fin 4 × C)) ℚ
  reduction_of_canonical_height_hypotheses : ℕ → ValuationSubring ℂ → Prop
  w : ℕ → ℝ
  Rel : ∀ m, O → (C → S.k m) → (C → C → S.k m) → Prop
namespace ModularDivisibilityData
variable {S : NumberFieldUltrafilterData} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] (D : ModularDivisibilityData S O C X)
abbrev residue_derivation_compatible := Derivation D.k₀ S.G S.G
def gen : (O × C) ⊕ X → S.G := Sum.elim (fun p => prime_weight_term S (D.x p.1 p.2)) fun χ => prime_weight_term S (D.l χ)
def K : IntermediateField D.k₀ S.G := IntermediateField.adjoin D.k₀ (Set.range D.gen)
def exists_equivariant_coordinate_algebra (χ : X) (c : O → C) : arithmetic_compatibility_of_three_comparisons S := D.l χ * ∏ o, D.x o (c o) ^ D.e χ o
def characteristic_locus (δ : D.residue_derivation_compatible) (o : O) (b : C) : S.G := ∑ c, prime_weight_term S (D.A o b c) * δ (prime_weight_term S (D.x o c))
def block_submodule (δ : D.residue_derivation_compatible) (o : O) (c : C) : S.G :=
  aeval (augmented_inverse_family (prime_weight_term S D.ζ) (fun e => prime_weight_term S (D.u e)) (D.characteristic_locus δ o) fun c' => prime_weight_term S (D.x o c' / D.x o c)) (D.W c)
def det_linear_evaluations_eq_det_mul_det (δ : D.residue_derivation_compatible) (a : arithmetic_compatibility_of_three_comparisons S) : S.G := (prime_weight_term S a)⁻¹ * δ (prime_weight_term S a)
def gaussian_twist_jet (δ : D.residue_derivation_compatible) (χ : X) : S.G := δ (D.det_linear_evaluations_eq_det_mul_det δ (D.l χ)) - ∑ o, D.e χ o * D.block_submodule δ o (D.c₀ o)
structure AffineRelationSystem : Prop where
  o : ↑D.k₀ = S.o
  alg : ∀ x, IsAlgebraic D.k₀ (prime_weight_term S x) → prime_weight_term S x ∈ D.k₀
  exi_138 : ∀ a ∈ D.K, a ∈ S.Pol_101
  pos : ∃ j, D.gen j ∉ D.k₀
  one : ∀ o, D.x o (D.c₀ o) = 1
  nz : ∀ o c m m', D.x o c m ≠ 0 → D.x o c m' ≠ 0
  exists_bounded_polynomial_constant : ∀ χ m, D.l χ m ≠ 0
  algebraic_relation_of_cofinite_specializations : prime_weight_term S D.ζ ∈ D.k₀ ∧ ∀ c, prime_weight_term S (D.u c) ∈ D.k₀
  wt : (∀ m, @DifferentialHeightData (S.k m) (S.exists_extension_matrix_data m) (D.reduction_of_canonical_height_hypotheses m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0)
  derivation_coordinate_eq_sum : ∃ 𝒟 : O → C → C → S.G, (∀ o c b, 𝒟 o c b ∈ D.K) ∧ ∀ (δ : D.residue_derivation_compatible) o c, δ (prime_weight_term S (D.x o c)) = ∑ b, 𝒟 o c b * D.characteristic_locus δ o b
  deriv_eq_sub_base_value : ∀ δ : D.residue_derivation_compatible, (∀ o b, δ (D.characteristic_locus δ o b) = 0) → ∀ o c, D.x o c 0 ≠ 0 →
    δ (D.det_linear_evaluations_eq_det_mul_det δ (D.x o c)) = D.block_submodule δ o c - D.block_submodule δ o (D.c₀ o)
  characteristic_locus_compatibility : ∀ (δ : D.residue_derivation_compatible) o (ω : C → arithmetic_compatibility_of_three_comparisons S) (d : C → C → arithmetic_compatibility_of_three_comparisons S), (∀ b, prime_weight_term S (ω b) = D.characteristic_locus δ o b) →
    (∀ c c', prime_weight_term S (d c c') = δ (prime_weight_term S (D.x o c' / D.x o c))) → ∀ᶠ m in (S.𝒰 : Filter ℕ), D.Rel m o (ω · m) fun c c' => d c c' m
  valuation_condition_12 : ∃ n : ℕ, ∀ m (v : AbsoluteValue (S.k m) ℝ) E o c, coordinate_subspace_1 v E → v 2⁻¹ ≤ E → (∀ e, v (D.u e m) ≤ E ∧ v (D.u e m)⁻¹ ≤ E) →
    D.x o c m ≠ 0 → (∀ c', v (D.x o c' m / D.x o c m) ≤ 1) → ∃ A : C → C → S.k m, (∀ b c', v (A b c') ≤ E ^ n) ∧
      ∀ ω d, D.Rel m o ω d → ∀ b, ω b = ∑ c', A b c' * d c c'
  tor : ∀ m (v : AbsoluteValue (S.k m) ℝ) (c : O → C) χ (V : ValuationSubring ℂ),
    (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → (∀ p : S.k m, (p : ℂ) ∈ V ↔ v p ≤ 1) →
      ¬ D.reduction_of_canonical_height_hypotheses m V → v (D.exists_equivariant_coordinate_algebra χ c m) = 1
abbrev NilpotentPeriodMap (O C X Φ : Type) := (O × C × C) ⊕ (X × (O → C)) ⊕ Φ
def pro_100 {Φ : Type} (φ : Φ → arithmetic_compatibility_of_three_comparisons S) : NilpotentPeriodMap O C X Φ → arithmetic_compatibility_of_three_comparisons S :=
  Sum.elim (fun p => D.x p.1 p.2.2 / D.x p.1 p.2.1) (Sum.elim (fun p => D.exists_equivariant_coordinate_algebra p.1 p.2) φ)
def period_map_absolute_value_bound {Φ k : Type} [Field k] {ρ : ℕ} (v : AbsoluteValue k ℝ) (ω : Fin ρ → O → C → k) (ξ : NilpotentPeriodMap O C X Φ → k)
    (d : Fin ρ → NilpotentPeriodMap O C X Φ → k) (c : O → C) (r : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧
  ((∃ o e, r = fun i => ω i o e) ∨ (∃ χ, r = fun i => (ξ (.inr (.inl (χ, c))))⁻¹ * d i (.inr (.inl (χ, c)))) ∨
    ∃ f, r = (fun i => d i (.inr (.inr f))) ∧ max 1 (v (ξ (.inr (.inr f)))) ^ 2 ≤ b)
variable {D}
omit [Fintype O] [Fintype C] [Fintype X] in
theorem dot_product_ad_eq (δ : D.residue_derivation_compatible) {a : S.G} (h : a ∈ D.k₀) : δ a = 0 := δ.map_algebraMap ⟨a, h⟩
omit [Fintype O] [Fintype C] [Fintype X] in
theorem derivation_int_mul_1 (δ : D.residue_derivation_compatible) (e : ℤ) (a : S.G) : δ (e * a) = e * δ a := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
omit [Fintype O] [Fintype C] [Fintype X] in
theorem map_rat_mem_of_inv_nat_mem (q : ℚ) : algebraMap ℚ S.G q ∈ D.k₀ := by
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

theorem prime_weight_factorization (χ : X) (c : O → C) : prime_weight_term S (D.exists_equivariant_coordinate_algebra χ c) = prime_weight_term S (D.l χ) * ∏ o, prime_weight_term S (D.x o (c o)) ^ D.e χ o := by
  simp only [exists_equivariant_coordinate_algebra, map_mul, map_prod, prime_weight_zpow]
theorem frame_generator_lift_property (j) : D.gen j ∈ D.K := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
theorem projective_generator_mem_degree_lt {Φ : Type} {φ : Φ → arithmetic_compatibility_of_three_comparisons S} (h : ∀ f, prime_weight_term S (φ f) ∈ D.K) (j) : prime_weight_term S (D.pro_100 φ j) ∈ D.K := by
  rcases j with ⟨o, c, c'⟩ | ⟨χ, c⟩ | f
  · exact (prime_weight_div _ _).symm ▸ div_mem (frame_generator_lift_property (.inl (o, c'))) (frame_generator_lift_property (.inl (o, c)))
  · exact (prime_weight_factorization χ c).symm ▸ mul_mem (frame_generator_lift_property (.inr χ)) (prod_mem fun o _ => zpow_mem (frame_generator_lift_property (.inl (o, c o))) _)
  · exact h f
theorem AffineRelationSystem.coordinate_evaluation_at_basepoint (hD : D.AffineRelationSystem) (χ : X) : D.exists_equivariant_coordinate_algebra χ D.c₀ = D.l χ := by simp [exists_equivariant_coordinate_algebra, hD.one]
theorem AffineRelationSystem.rep (hD : D.AffineRelationSystem) {a : S.G} (h : a ∈ D.K) : ∃ z, prime_weight_term S z = a :=
  let ⟨z, _, e, _⟩ := hD.exi_138 a h
  ⟨z, e.symm⟩
theorem AffineRelationSystem.character_derivative_formula (hD : D.AffineRelationSystem) (δ : D.residue_derivation_compatible) (χ : X) {c : O → C} (hc : ∀ o, D.x o (c o) 0 ≠ 0) :
    D.det_linear_evaluations_eq_det_mul_det δ (D.exists_equivariant_coordinate_algebra χ c) = D.det_linear_evaluations_eq_det_mul_det δ (D.l χ) + ∑ o, D.e χ o * D.det_linear_evaluations_eq_det_mul_det δ (D.x o (c o)) := by
  simp only [det_linear_evaluations_eq_det_mul_det, prime_weight_factorization]
  exact derivation_eval_quotient δ _ _ _ (fun o => prime_weight_ne_zero_iff_eventually.2 (.of_forall fun m => hD.nz _ _ _ _ (hc o))) (prime_weight_ne_zero_iff_eventually.2 (.of_forall (hD.exists_bounded_polynomial_constant χ)))
theorem AffineRelationSystem.exists_theta_addition_numerator (hD : D.AffineRelationSystem) {ρ : ℕ} (δ : Fin ρ → D.residue_derivation_compatible) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Φ : Type} {φ : Φ → arithmetic_compatibility_of_three_comparisons S}
    (h : ∀ f, prime_weight_term S (φ f) ∈ D.K) : ∃ (d : Fin ρ → NilpotentPeriodMap O C X Φ → arithmetic_compatibility_of_three_comparisons S) (ω : Fin ρ → O → C → arithmetic_compatibility_of_three_comparisons S),
      (∀ i j, prime_weight_term S (d i j) = δ i (prime_weight_term S (D.pro_100 φ j))) ∧ ∀ i o b, prime_weight_term S (ω i o b) = D.characteristic_locus (δ i) o b := by
  choose d hd using fun i j => hD.rep (hK i _ (projective_generator_mem_degree_lt h j))
  choose z hz using fun i (p : O × C) => hD.rep (hK i _ (frame_generator_lift_property (.inl p)))
  exact ⟨d, fun i o b => ∑ c, D.A o b c * z i (o, c), hd, fun i o b => by
    simp only [map_sum, map_mul, hz]; rfl⟩

theorem AffineRelationSystem.use (hD : D.AffineRelationSystem) [Nonempty C] (h0 : integral_differential_tensor_lattice) (h_arg_10914 : polynomial_atlas_arithmetic_condition) {ρ : ℕ} (trace_bound_of_entry_bounds : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.residue_derivation_compatible) {Φ τ : Type} [Fintype Φ] [Fintype τ] {φ : Φ → arithmetic_compatibility_of_three_comparisons S} (hφ : ∀ f, prime_weight_term S (φ f) ∈ D.K)
    {d : Fin ρ → NilpotentPeriodMap O C X Φ → arithmetic_compatibility_of_three_comparisons S} {ω : Fin ρ → O → C → arithmetic_compatibility_of_three_comparisons S} (hd : ∀ i j, prime_weight_term S (d i j) = δ i (prime_weight_term S (D.pro_100 φ j)))
    (hω : ∀ i o b, prime_weight_term S (ω i o b) = D.characteristic_locus (δ i) o b) (t : τ → arithmetic_compatibility_of_three_comparisons S) (ht : ∀ x, prime_weight_term S (t x) ∈ D.k₀) (a n : ℕ) (ha : 0 < a)
    (y y' : arithmetic_compatibility_of_three_comparisons S) (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (c : O → C) (E P : ℝ),
      (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → coordinate_subspace_1 v E → (∀ x, v (t x m) ≤ E) →
      (∀ (r : Fin ρ → Fin ρ → S.k m) (b : Fin ρ → ℝ), (∀ j, period_map_absolute_value_bound v (fun i o e => ω i o e m) (D.pro_100 φ · m) (fun i j => d i j m) c (r j) (b j)) →
        v (Matrix.of r).det ≤ P * ∏ j, b j) → v (y m) ≤ E ^ n * P ^ a ∧ v (y' m) ≤ E ^ n * P ^ a) :
    prime_weight_term S y / prime_weight_term S y' ∈ D.k₀ := by
  classical
  obtain ⟨n₀, h2⟩ := hD.valuation_condition_12
  have eK : IntermediateField.adjoin D.k₀ (Set.range fun j => prime_weight_term S (D.pro_100 φ j)) = D.K :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact projective_generator_mem_degree_lt hφ j))
      (IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨⟨o, c⟩ | χ, rfl⟩
        · exact ⟨.inl (o, D.c₀ o, c), congrArg (prime_weight_term S) ((congrArg (D.x o c / ·) (hD.one o)).trans (div_one _))⟩
        · exact ⟨.inr (.inl (χ, D.c₀)), congrArg (prime_weight_term S) (hD.coordinate_evaluation_at_basepoint χ)⟩))
  refine derivation_coordinate_bound h0 h_arg_10914 D.k₀ hD.o a (n + (Fintype.card (Fin ρ → C) + n₀ * ρ) * a) ha (D.pro_100 φ) δ d
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)) D.reduction_of_canonical_height_hypotheses D.w (fun j => hD.exi_138 _ (projective_generator_mem_degree_lt hφ j))
    (by rw [eK, trace_bound_of_entry_bounds]) (fun i j => (hd i j).symm) hD.wt.1 hD.wt.2 (Sum.elim t (augmented_inverse_family 2⁻¹ D.u D.u D.u)) (by
      rintro (x | x)
      · exact ht x
      · exact augmented_inverse_family_property (fun z => prime_weight_term S z ∈ D.k₀) (by rw [prime_weight_inv, map_ofNat]; exact inv_mem (ofNat_mem _ 2))
          (fun c => ⟨hD.algebraic_relation_of_cofinite_specializations.2 c, inv_mem (hD.algebraic_relation_of_cofinite_specializations.2 c)⟩) hD.algebraic_relation_of_cofinite_specializations.2 hD.algebraic_relation_of_cofinite_specializations.2 x) y y' ?_
  have h1 := eventually_all.2 fun i => eventually_all.2 fun o =>
    hD.characteristic_locus_compatibility (δ i) o (ω i o) (fun c c' => d i (.inl (o, c, c'))) (hω i o) fun c c' => hd i _
  filter_upwards [h, h1] with m h h1
  clear eK hd hω ht trace_bound_of_entry_bounds
  refine ⟨h.1, fun v => ?_⟩
  choose c hc using fun o => Finite.exists_max fun c => v (D.x o c m)
  have hb : ∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1 := fun o => by
    have a1 : v 1 ≤ v (D.x o (c o) m) := (congrArg v (congrFun (hD.one o) m)).ge.trans (hc o _)
    rw [map_one] at a1
    exact ⟨v.pos_iff.1 (by linarith), fun c' => by rw [map_div₀]; exact div_le_one_of_le₀ (hc o c') (v.nonneg _)⟩
  refine ⟨{j | Sum.elim (fun p => p.2.1 = c p.1) (Sum.elim (fun p => p.2 = c) fun _ => True) j}, ?_,
    fun E R hE ht hR hM => ?_⟩
  · rintro (p | ⟨χ, c'⟩ | f) hj e
    · exact absurd e Bool.false_ne_true
    · obtain rfl : c' = c := hj
      refine ⟨?_, fun V => hD.tor m v _ χ V hb⟩
      change D.l χ m * (∏ o, D.x o (c' o) ^ D.e χ o) m ≠ 0
      rw [Finset.prod_apply]
      exact mul_ne_zero (hD.exists_bounded_polynomial_constant χ m) (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (hb o).1)
    · exact absurd e Bool.false_ne_true
  have inverse_matrix_relations : 1 ≤ E ^ n₀ := one_le_pow₀ hE.1
  have := h.2 v c E (E ^ (Fintype.card (Fin ρ → C) + n₀ * ρ) * R) hb hE (fun x => ht (.inl x)) fun r b hr => by
    have evr_100 : ∀ j, b j ≤ E ^ n₀ * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) inverse_matrix_relations
    have exi_122 : ∀ j, 0 ≤ E ^ n₀ * b j := fun j => (zero_le_one.trans (hr j).1).trans (evr_100 j)
    refine (valuation_determinant_bound (C := C) hE hR (fun j => (local_factor_pos _ _ _ _).le) hM exi_122 fun j => ?_).trans (le_of_eq ?_)
    · obtain ⟨a1, ⟨o, e, a2⟩ | ⟨χ, a2⟩ | ⟨f, a2, a3⟩⟩ := hr j
      · obtain ⟨A, a3, le_one_sub_inv_mul⟩ := h2 m v E o (c o) hE (ht (.inr none))
          (fun e => ⟨ht (.inr (some (0, e))), ht (.inr (some (1, e)))⟩) (hb o).1 (hb o).2
        refine ⟨A e, fun c' => .inl (o, c o, c'), a2.trans (funext fun i => (le_one_sub_inv_mul _ _ (h1 i o) e).trans ?_),
          fun c' => ⟨rfl, mul_le_mul (a3 e c') (le_trans ?_ a1) (local_factor_pos _ _ _ _).le (zero_le_one.trans inverse_matrix_relations)⟩⟩
        · rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) ((congrArg (· * _) inv_one).trans (one_mul _)).symm
        · exact le_of_eq ((congrArg (· ^ 2) (max_eq_left ((hb o).2 c'))).trans (one_pow 2))
      · exact GermExpressionBound.one' (exi_122 j) ⟨Sum.inr (Sum.inl (χ, c)), rfl, a2, a1.trans (evr_100 j)⟩
      · exact GermExpressionBound.one' (exi_122 j) ⟨Sum.inr (Sum.inr f), trivial,
          a2.trans (funext fun i => ((congrArg (· * _) inv_one).trans (one_mul _)).symm), a3.trans (evr_100 j)⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      ring
  rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
end ModularDivisibilityData

end is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
