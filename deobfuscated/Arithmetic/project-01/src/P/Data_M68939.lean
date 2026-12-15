import P.EmbeddingParameterCondition_M94429
import P.FiniteCoordinateProjection_M12841
import P.ExistsBoundedAnnihilatorOfAeval_M43443
import P.SublatticeShiftAndTailConditions_M25132
import P.ArithmeticAction_M01580
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedPolynomial_5.ContainsSpecialLinear_1
open AlgebraicCoordinates_1 MvPolynomial Module IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal
noncomputable section
variable {ν : ℕ}

structure Equ_100 : Type 1 where
  σ : RationalUltrascale
  K : σ.I → translated_modular_norm
  neg : ∀ c : ℕ, (σ.uniform_bound_of_projective_generators fun i => (finrank ℚ (K i).F : ℝ) ^ c * (1 + number_field_real_constant_1 (K i).F)) = 0
def Equ_100.GeneratedFunctionAlgebra (F : Equ_100) (a : F.σ.Q) : Prop := (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F) ∧ F.σ.recursive_weight_bound ![1, a] ≠ ⊤
theorem Equ_100.exists_subfield_generated_functions (F : Equ_100) : ∃ E : Subfield F.σ.Q, ∀ a, a ∈ E ↔ F.GeneratedFunctionAlgebra a := by
  have k : ∀ {a b c g : F.σ.Q}, F.GeneratedFunctionAlgebra a → F.GeneratedFunctionAlgebra b → (∀ᶠ i in F.σ.U, F.σ.rep a i ∈ (F.K i).F → F.σ.rep b i ∈ (F.K i).F →
      F.σ.rep c i ∈ (F.K i).F) → g ≠ 0 → (∀ O : ValuationSubring F.σ.Q, O.valuation g * max 1 (O.valuation c) ≤
        max 1 (O.valuation a) * max 1 (O.valuation b)) → F.GeneratedFunctionAlgebra c := fun ha hb h symmetric_shear_conjugation wed_100 =>
    ⟨by filter_upwards [ha.1, hb.1, h] with i h1 h2 h3 using h3 h1 h2,
      ne_top_of_le_ne_top (add_ne_top.2 ⟨ha.2, hb.2⟩) (F.σ.pair_weight_triangle_bound symmetric_shear_conjugation fun O _ => wed_100 O)⟩
  have c : ∀ q : ℤ, F.GeneratedFunctionAlgebra q := fun q => by
    rw [← map_intCast (algebraMap base_field F.σ.Q)]
    exact ⟨(F.σ.submodule_limit_of_constant _).mono fun i h => h ▸ intCast_mem _ q, (F.σ.projective_condition_of_base_field _).2.2⟩
  have m : ∀ {a b}, F.GeneratedFunctionAlgebra a → F.GeneratedFunctionAlgebra b → F.GeneratedFunctionAlgebra (a * b) := fun ha hb =>
    k ha hb ((F.σ.submodule_limit_model_mul _ _).mono fun i h => h ▸ mul_mem) one_ne_zero fun O => by
      rw [map_one, one_mul, map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
  refine ⟨{ carrier := {a | F.GeneratedFunctionAlgebra a}, mul_mem' := m, one_mem' := by simpa using c 1, zero_mem' := by simpa using c 0
            add_mem' := fun ha hb => ?_, neg_mem' := fun ha => by simpa using m (c (-1)) ha
            inv_mem' := fun a ha => ?_ }, fun _ => Iff.rfl⟩
  · refine k ha hb ((F.σ.submodule_limit_model_add _ _).mono fun i h => h ▸ add_mem) one_ne_zero fun O => ?_
    rw [map_one, one_mul]
    exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add _ _).trans (max_le
      ((le_max_right _ _).trans (le_mul_of_one_le_right' (le_max_left _ _)))
      ((le_max_right _ _).trans (le_mul_of_one_le_left' (le_max_left _ _)))))
  · rcases eq_or_ne a 0 with rfl | a0
    · rw [_root_.inv_zero]; exact ha
    refine k ha ha ((F.σ.submodule_limit_model_inv_1 _).mono fun i h h1 _ => h ▸ inv_mem h1) a0 fun O => ?_
    refine le_trans ?_ (le_mul_of_one_le_right' (le_max_left _ _))
    rcases max_choice 1 (O.valuation a⁻¹) with e | e <;> rw [e]
    · rw [mul_one]; exact le_max_right _ _
    · rw [← map_mul, mul_inv_cancel₀ a0, map_one]; exact le_max_left _ _
theorem Equ_100.weight_ne_top_of_coordinate_bounds (F : Equ_100) {ι : Type} [Fintype ι] (a : ι → F.σ.Q) (h : ∀ i, F.GeneratedFunctionAlgebra (a i)) : F.σ.recursive_weight_bound a ≠ ⊤ := by
  rcases eq_or_ne a 0 with rfl | a0
  · exact (F.σ.recursive_weight_const_eq_zero 0).trans_ne zero_ne_top
  have := F.σ.weight_le_of_valuation_le a (fun o : Option ι => o.elim 1 a) a0 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact RationalUltrascale.map_sup_coordinate_valuation_le O a id rfl fun i => RationalUltrascale.valuation_le_sup_coordinate O (fun o : Option ι => o.elim 1 a) (some i)
  rw [Nat.cast_one, one_mul, one_mul] at this
  exact ne_top_of_le_ne_top (F.σ.recursive_weight_ne_top_of_pair a fun j => (h j).2) this
theorem Equ_100.frames (hV : number_field_extension_condition_16) (F : Equ_100) (Ω : IntermediateField base_field F.σ.Q) {B : Type} [Fintype B] {n : ℕ}
    (D : Fin n → Derivation base_field Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) (u : B → Fin n → Ω)
    (hu : ∀ β, eval_coordinate_pair D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin base_field (Set.range y)) (u β i)) (h1 : ∀ a, F.GeneratedFunctionAlgebra (y a))
    (h2 : ∀ β i, F.GeneratedFunctionAlgebra (u β i)) : F.σ.valuation_family_bound (fun β => (eval_coordinate_pair D (u β)).1) (fun β i => (u β i : F.σ.Q)) 0 := by
  obtain ⟨E, hE⟩ := F.exists_subfield_generated_functions
  let z : w_arith.V.FieldValuedPoint Ω F.σ.Q := ⟨⊤, Ω.val.toRingHom.comp (Subring.subtype ⊤)⟩
  have mixed_monomial_coordinate : ∀ g : Ω, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.GeneratedFunctionAlgebra (augmented_coordinates_3 y u o : Ω) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 b, h2 p.1 p.2]
  have hT : SublatticeShiftAndTailConditions F.σ F.K := fun C => by
    have := F.σ.filter_weight_le_of_eventually_le (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + number_field_real_constant_1 (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + number_field_real_constant_1 (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  refine F.σ.valuation_condition_of_arbitrarily_small (F.weight_ne_top_of_coordinate_bounds _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := arithmetic_valuation_hypothesis_3.dual_coordinate_evaluation hV D y hy u hu alg ε hε
  simpa only [mixed_monomial_coordinate] using h F.σ z F.K hT (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
    rw [mixed_monomial_coordinate]
    exact ((hE _).1 ((Subfield.closure_le (t := E.comap Ω.val.toRingHom)).2
      (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

def has_bounded_valuation_representation (σ : RationalUltrascale) (f : ∀ O : ValuationSubring σ.Q, O.ValueGroup) (c : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → σ.Q), b ≠ 0 ∧ (∀ O, sup_coordinate_valuation O b = f O) ∧ σ.recursive_weight_bound b ≤ c
theorem sup_coordinate_valuation_prod {L ι ι' : Type} [Field L] [Fintype ι] [Fintype ι'] (O : ValuationSubring L) (a : ι → L) (b : ι' → L) :
    sup_coordinate_valuation O (fun p : ι × ι' => a p.1 * b p.2) = sup_coordinate_valuation O a * sup_coordinate_valuation O b :=
  le_antisymm (Finset.sup_le fun p _ => (map_mul _ _ _).trans_le (mul_le_mul' (RationalUltrascale.valuation_le_sup_coordinate O a p.1) (RationalUltrascale.valuation_le_sup_coordinate O b p.2)))
    (RationalUltrascale.map_sup_coordinate_valuation_le O a (· * sup_coordinate_valuation O b) (zero_mul _) fun i => RationalUltrascale.map_sup_coordinate_valuation_le O b (O.valuation (a i) * ·) (mul_zero _) fun j =>
      (map_mul _ _ _).ge.trans (RationalUltrascale.valuation_le_sup_coordinate O (fun p : ι × ι' => a p.1 * b p.2) (i, j)))
theorem outer_product_ne_zero {L ι ι' : Type} [Field L] {a : ι → L} {b : ι' → L} (ha : a ≠ 0) (hb : b ≠ 0) :
    (fun p : ι × ι' => a p.1 * b p.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  exact fun e => mul_ne_zero hi hj (congrFun e (i, j))
theorem exists_valuation_product_decomposition (σ : RationalUltrascale) {ι : Type} {τ : ι → Type} [∀ i, Fintype (τ i)] (b : ∀ i, τ i → σ.Q) (h : ∀ i, b i ≠ 0)
    (s : Finset ι) : ∃ (κ : Type) (_ : Fintype κ) (a : κ → σ.Q), a ≠ 0 ∧ (∀ O, sup_coordinate_valuation O a = ∏ i ∈ s, sup_coordinate_valuation O (b i)) ∧
      σ.recursive_weight_bound a = ∑ i ∈ s, σ.recursive_weight_bound (b i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, fun e => one_ne_zero (congrFun e ()), fun O => by simp [sup_coordinate_valuation],
      σ.recursive_weight_const_eq_zero 1⟩
  | cons i s hi ih =>
    obtain ⟨κ, _, a, h1, h2, h3⟩ := ih
    exact ⟨_, inferInstance, _, outer_product_ne_zero (h i) h1, fun O => by rw [sup_coordinate_valuation_prod, h2, Finset.prod_cons], by
      rw [σ.product_weight_eq_add (h i) h1, h3, Finset.sum_cons]⟩
theorem has_bounded_valuation_representation.mul {σ : RationalUltrascale} {f f' c c'} (h : has_bounded_valuation_representation σ f c) (h' : has_bounded_valuation_representation σ f' c') : has_bounded_valuation_representation σ (fun O => f O * f' O) (c + c') := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨ι', _, b, evr_100, blm_100, def_100⟩ := h'
  exact ⟨_, inferInstance, _, outer_product_ne_zero a1 evr_100, fun O => by rw [sup_coordinate_valuation_prod, a2, blm_100], (σ.product_weight_eq_add a1 evr_100).trans_le (add_le_add a3 def_100)⟩
theorem has_bounded_valuation_representation.pow {σ : RationalUltrascale} {f c} (h : has_bounded_valuation_representation σ f c) (n : ℕ) : has_bounded_valuation_representation σ (fun O => f O ^ n) (n * c) := by
  obtain ⟨ι, _, a, a1, a2, a3⟩ := h
  obtain ⟨κ, _, b, evr_100, blm_100, def_100⟩ := exists_valuation_product_decomposition σ (fun _ : Fin n => a) (fun _ => a1) Finset.univ
  exact ⟨κ, inferInstance, b, evr_100, fun O => by simp [blm_100, a2], by
    rw [def_100, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_right a3 _⟩
theorem has_bounded_valuation_representation.witt_filtration_finset_prod {σ : RationalUltrascale} {ι : Type} [Fintype ι] {f : ι → ∀ O : ValuationSubring σ.Q, O.ValueGroup} {c}
    (h : ∀ i, has_bounded_valuation_representation σ (f i) c) : has_bounded_valuation_representation σ (fun O => ∏ i, f i O) (Fintype.card ι * c) := by
  choose τ _ a a1 a2 a3 using h
  obtain ⟨κ, _, b, evr_100, blm_100, def_100⟩ := exists_valuation_product_decomposition σ a a1 Finset.univ
  exact ⟨κ, inferInstance, b, evr_100, fun O => by simp [blm_100, a2], def_100.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a3 i).trans_eq
    (nsmul_eq_mul _ _))⟩
theorem exists_deriv_on_transcendence_basis {ι Φ : Type} [Field Φ] [Algebra base_field Φ] {t : ι → Φ} (hb : IsTranscendenceBasis base_field t) (x : ι → Φ) :
    ∃ D : Derivation base_field Φ Φ, ∀ i, D (t i) = x i := by
  let f : MvPolynomial ι base_field →ₐ[base_field] Φ := aeval t
  let g : MvPolynomial ι base_field →ₐ[base_field] TrivSqZeroExt Φ Φ := aeval fun s => .inl (t s) + .inr (x s)
  have hfg : (TrivSqZeroExt.fstHom base_field Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial ι base_field) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι base_field) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι base_field) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial ι base_field) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial ι base_field) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι base_field)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial ι base_field)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial ι base_field)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial ι base_field) (FractionRing (MvPolynomial ι base_field)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial ι base_field] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom base_field Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun i => ?_⟩
  · have := h2 (algebraMap base_field _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · change (φ (t i)).snd = x i
    simpa [f, g] using congrArg TrivSqZeroExt.snd (h2 (X i))


theorem Equ_100.equivariant_deriv_estimate (hV : number_field_extension_condition_16) (F : Equ_100) {B τ : Type} [Fintype B] [Fintype τ] [DecidableEq τ]
    (D : τ → Derivation base_field F.σ.Q F.σ.Q) (y : τ → F.σ.Q) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → τ → F.σ.Q) (j : B → F.σ.Q) (hj : ∀ β, (Matrix.of fun a i => D a (u β i) / u β i).det = j β)
    (eventually_eq_of_equal_invariants : ∀ β, j β ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin base_field (Set.range y)) (u β i)) (h1 : ∀ a, F.GeneratedFunctionAlgebra (y a))
    (h2 : ∀ β i, F.GeneratedFunctionAlgebra (u β i)) : F.σ.valuation_family_bound j (fun β i => u β ((Fintype.equivFin τ).symm i)) 0 := by
  obtain ⟨E, hE⟩ := F.exists_subfield_generated_functions
  generalize (Fintype.equivFin τ).symm = e
  let z : w_arith.V.FieldValuedPoint F.σ.Q F.σ.Q := ⟨⊤, Subring.subtype ⊤⟩
  have mixed_monomial_coordinate : ∀ g, z.val g = g := fun g => dif_pos trivial
  have hp : ∀ o, F.GeneratedFunctionAlgebra (augmented_coordinates_3 (y ∘ e) (fun β => u β ∘ e) o) := by
    rintro (_ | b | p)
    exacts [(hE _).1 E.one_mem, h1 _, h2 _ _]
  have hT : SublatticeShiftAndTailConditions F.σ F.K := fun C => by
    have := F.σ.filter_weight_le_of_eventually_le (C := 0) (g := fun i => (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + number_field_real_constant_1 (F.K i).F))
      (f := fun i => C * (finrank ℚ (F.K i).F : ℝ) ^ (C + 1) * (1 + number_field_real_constant_1 (F.K i).F)) zero_le_one (Nat.cast_nonneg C)
      (.of_forall fun i => le_of_eq (by ring))
    rwa [F.neg, mul_zero, ofReal_one, one_mul, nonpos_iff_eq_zero] at this
  have e1 : ∀ β, eval_coordinate_pair (D ∘ e) (u β ∘ e) = j β := fun β =>
    (Matrix.det_submatrix_equiv_self e (Matrix.of fun a i => D a (u β i) / u β i)).trans (hj β)
  refine F.σ.valuation_condition_of_arbitrarily_small (F.weight_ne_top_of_coordinate_bounds _ hp) fun ε hε => ?_
  obtain ⟨G, hG, h⟩ := arithmetic_valuation_hypothesis_3.dual_coordinate_evaluation hV (D ∘ e) (y ∘ e) (fun a b => (hy _ _).trans (by simp)) (fun β => u β ∘ e)
    (fun β => e1 β ▸ eventually_eq_of_equal_invariants β) (fun β i => by rw [e.surjective.range_comp]; exact alg β _) ε hε
  simpa only [mixed_monomial_coordinate, e1, Function.comp_apply] using h F.σ z F.K hT (fun _ _ => trivial)
    ((eventually_all_finset G).2 fun g hg => by
      rw [mixed_monomial_coordinate]
      exact ((hE _).1 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => (hE _).2 (hp o)) (hG g hg))).1)

theorem derivation_on_adjoined_generators {R Q ι : Type} [CommRing R] [Field Q] [Algebra R Q] {κ : Subfield Q} {y : ι → Q} (𝒟 : Derivation R Q Q)
    (D : Derivation κ (adjoin κ (Set.range y)) (adjoin κ (Set.range y))) (h0 : ∀ x ∈ κ, 𝒟 x = 0)
    (h1 : ∀ b, 𝒟 (y b) = D ⟨y b, subset_adjoin _ _ ⟨b, rfl⟩⟩) (w : adjoin κ (Set.range y)) : 𝒟 w = D w := by
  obtain ⟨w, hw⟩ := w
  induction hw using adjoin_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact h1 b
  | algebraMap x => exact (h0 x x.2).trans (congrArg Subtype.val (D.map_algebraMap x)).symm
  | add x y hx hy a b =>
    refine (𝒟.map_add x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.map_add ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (· + ·) a b
  | inv x hx a =>
    refine (𝒟.leibniz_inv x).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz_inv ⟨x, hx⟩)).symm)
    exact congrArg (-x⁻¹ ^ 2 * ·) a
  | mul x y hx hy a b =>
    refine (𝒟.leibniz x y).trans (Eq.trans ?_ (congrArg Subtype.val (D.leibniz ⟨x, hx⟩ ⟨y, hy⟩)).symm)
    exact congrArg₂ (fun p q => x * p + y * q) b a

theorem exists_unit_valuation_chart {Q : Type} [Field Q] (O : ValuationSubring Q) {τ : Q} (h0 : τ ≠ 0) {m : O.ValueGroup} (h1 : 1 ≤ m)
    (h2 : O.valuation τ ≤ m) : ∃ k : Fin 3, O.valuation (![τ, 1 + τ, 1 + τ⁻¹] k) = 1 ∧
      1 ≤ O.valuation (![1, 1, -τ⁻¹ ^ 2] k / ![τ, 1 + τ, 1 + τ⁻¹] k) * m ^ 2 := by
  have k : ∀ w : Q, O.valuation w = 1 → O.valuation w = 1 ∧ 1 ≤ O.valuation (1 / w) * m ^ 2 := fun w h =>
    ⟨h, by rw [map_div₀, h, map_one, div_one, one_mul]; exact one_le_pow_of_one_le' h1 2⟩
  rcases lt_trichotomy (O.valuation τ) 1 with h | h | h
  · exact ⟨1, k _ (O.valuation.map_one_add_of_lt h)⟩
  · exact ⟨0, k _ h⟩
  · have e := O.valuation.map_one_add_of_lt (x := τ⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
    refine ⟨2, e, ?_⟩
    show 1 ≤ O.valuation (-τ⁻¹ ^ 2 / (1 + τ⁻¹)) * m ^ 2
    rw [map_div₀, e, div_one, Valuation.map_neg, map_pow, ← mul_pow]
    refine one_le_pow_of_one_le' (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)) 2
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]

theorem Equ_100.exists_joint_modular_model {ν : ℕ} (hV : number_field_extension_condition_16) (F : Equ_100) (s : Finset F.σ.Q) (hs : ∀ a ∈ s, F.GeneratedFunctionAlgebra a) (κ : Subfield F.σ.Q)
    (hκ : κ = Subfield.closure s) : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ ∀ (n : ℕ) (y : Fin n → Fin ν → F.σ.Q), (∀ i a, F.GeneratedFunctionAlgebra (y i a)) →
    AlgebraicIndependent κ (fun p : Fin n × Fin ν => y p.1 p.2) →
    ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range (y i))) (adjoin κ (Set.range (y i))))
      (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range (y i)))),
    (∀ i a b, D i a ⟨y i b, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) → (∀ i, ∀ u ∈ U i, eval_coordinate_pair (D i) u ≠ 0) →
    ∀ (ι : Type) [Fintype ι] (a : ι → F.σ.Q) (g : Fin n → F.σ.Q) (p r : ℕ) (f : Fin n → ∀ O : ValuationSubring F.σ.Q, O.ValueGroup)
      (c : ℝ≥0∞), a ≠ 0 → (∀ i, g i ≠ 0 ∧ has_bounded_valuation_representation F.σ (f i) c) → (∀ O, Over base_field O → ∀ i, ∃ u ∈ U i,
        (∀ b, O.valuation (u b : F.σ.Q) = 1) ∧
          O.valuation (g i) * sup_coordinate_valuation O a ^ p ≤ O.valuation (eval_coordinate_pair (D i) u).1 ^ r * f i O) →
      n * (p * F.σ.recursive_weight_bound a) ≤ n * c + r * c₀ := by
  classical
  obtain ⟨E, hE⟩ := F.exists_subfield_generated_functions
  obtain ⟨t, -, hm⟩ := exists_maximal_algebraicIndependent (R := base_field) ∅ (s : Set F.σ.Q) (Set.empty_subset _)
    algebraicIndependent_empty
  haveI : Fintype t := (s.finite_toSet.subset hm.prop.2).fintype
  have inu_100 : AlgebraicIndependent base_field ((↑) : t → F.σ.Q) := hm.prop.1
  have h_loc_951 : ∀ l : t, l.1 ∈ κ := fun l => hκ ▸ Subfield.subset_closure (hm.prop.2 l.2)
  have h_le_7232 : κ ≤ E := hκ ▸ Subfield.closure_le.2 fun a ha => (hE a).2 (hs a ha)
  have halg : ∀ S, t ⊆ S → ∀ a ∈ κ, IsAlgebraic (adjoin base_field S) a := fun S hS a ha => by
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le
      (t := (algebraicClosure (adjoin base_field S) F.σ.Q).toSubfield)).2 (fun a ha => ?_) (hκ ▸ ha))
    refine mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (IsAlgebraic.tower_top_of_subalgebra_le
      (Algebra.adjoin_mono ((Set.image_id t).trans_subset hS)) (by_contra fun hc => hc ?_)))
    exact isAlgebraic_algebraMap (⟨a, Algebra.subset_adjoin ⟨a, hm.le_of_ge ⟨hm.prop.1.insert hc,
      Set.insert_subset ha hm.prop.2⟩ (Set.subset_insert _ _) (Set.mem_insert _ _), rfl⟩⟩ : Algebra.adjoin base_field (id '' t))
  let T : Option t → F.σ.Q := fun o => o.elim 1 (↑)
  have hT : has_bounded_valuation_representation F.σ (fun O => sup_coordinate_valuation O T) (F.σ.recursive_weight_bound T) :=
    ⟨_, inferInstance, T, fun e => one_ne_zero (congrFun e none), fun _ => rfl, le_rfl⟩
  refine ⟨(2 * Fintype.card t : ℕ) * F.σ.recursive_weight_bound T, mul_ne_top (natCast_ne_top _) (F.weight_ne_top_of_coordinate_bounds T (by
    rintro (_ | l); exacts [(hE _).1 E.one_mem, (hE _).1 (h_le_7232 (h_loc_951 l))])),
    fun n y hy ind D U hD hU ι _ a g p r f c a0 hg loc => ?_⟩
  have hQ : ∀ c, algebraMap base_field F.σ.Q c ∈ (algebraicClosure κ F.σ.Q).toSubfield := fun c => mem_algebraicClosure_iff.2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq (Rat.castHom κ) (algebraMap base_field F.σ.Q)
      (RingHom.injective _) (RingHom.ext_rat _ _))
  have hY := inu_100.sumElim_of_tower (S := (algebraicClosure κ F.σ.Q).toSubfield.toIntermediateField hQ)
    (Set.range_subset_iff.2 fun l => ⟨⟨l, (algebraicClosure κ F.σ.Q).algebraMap_mem ⟨l, h_loc_951 l⟩⟩, rfl⟩)
    ind.algebraicClosure
  obtain ⟨Y, split_variable_equiv⟩ : ∃ Y, Y = Sum.elim (fun p : Fin n × Fin ν => y p.1 p.2) ((↑) : t → F.σ.Q) := ⟨_, rfl⟩
  rw [← split_variable_equiv] at hY
  have mixed_anticommutator_eq_scaled_delta : ∀ i b, y i b = Y (.inl (i, b)) := fun _ _ => split_variable_equiv ▸ rfl
  have y2 : ∀ l : t, l.1 = Y (.inr l) := fun _ => split_variable_equiv ▸ rfl
  obtain ⟨W, tez_100, twm_100⟩ := exists_isTranscendenceBasis_superset (R := base_field) (s := Set.range Y) hY.to_subtype_range
  choose 𝒟 h_loc_11149 using fun q => exists_deriv_on_transcendence_basis twm_100 fun w => if Y q = w then 1 else 0
  have dual : ∀ q q', 𝒟 q (Y q') = if q = q' then 1 else 0 := fun q q' =>
    (h_loc_11149 q ⟨_, tez_100 ⟨q', rfl⟩⟩).trans (if_congr hY.injective.eq_iff rfl rfl)
  have shifted_commutator_sandwich_eq_zero : ∀ q, ∀ x ∈ κ, 𝒟 (.inl q) x = 0 := fun q x hx => (Submodule.mem_bot _).1
    (derivation_mem_of_is_algebraic (𝒟 (.inl q)) t ⊤ (fun _ _ => mem_top) ⊥ (fun l hl => (Submodule.mem_bot _).2
      ((congrArg _ (y2 ⟨l, hl⟩)).trans ((dual _ _).trans (if_neg Sum.inl_ne_inr)))) mem_top (halg t le_rfl x hx))
  have mul_106 : ∀ i b (w : adjoin κ (Set.range (y i))), 𝒟 (.inl (i, b)) w = D i b w := fun i b =>
    derivation_on_adjoined_generators _ _ (shifted_commutator_sandwich_eq_zero _) fun b' => by
      rw [hD, mixed_anticommutator_eq_scaled_delta, dual]
      by_cases e : b = b' <;> simp [e]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ i i' b, i ≠ i' → ∀ w : adjoin κ (Set.range (y i')), 𝒟 (.inl (i, b)) w = 0 := fun i i' b e =>
    derivation_on_adjoined_generators _ 0 (shifted_commutator_sandwich_eq_zero _) fun b' => by rw [Derivation.zero_apply, mixed_anticommutator_eq_scaled_delta, dual]; simp [e]
  have t0 : ∀ l : t, l.1 ≠ 0 := inu_100.ne_zero
  have t1 : ∀ l : t, 1 + l.1 ≠ 0 := fun l e => inu_100.transcendental l (by
    rw [eq_neg_of_add_eq_zero_right e]; exact isAlgebraic_one.neg)
  let w : Fin 3 → t → F.σ.Q := fun k l => ![l.1, 1 + l.1, 1 + l.1⁻¹] k
  let d : Fin 3 → t → F.σ.Q := fun k l => ![1, 1, -l.1⁻¹ ^ 2] k
  have h_mem_2463 : ∀ k l, w k l ∈ κ := fun k l => by
    fin_cases k
    exacts [h_loc_951 l, add_mem κ.one_mem (h_loc_951 l), add_mem κ.one_mem (inv_mem (h_loc_951 l))]
  have wd : ∀ q k l, 𝒟 q (w k l) = d k l * 𝒟 q l := fun q k l => by
    fin_cases k <;> simp [w, d, Derivation.leibniz_inv]
  have wei_121 : ∀ k l, d k l / w k l ≠ 0 := fun k l => by
    fin_cases k
    exacts [div_ne_zero one_ne_zero (t0 l), div_ne_zero one_ne_zero (t1 l),
      div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (t0 l)))) fun e => t1 l (by
        have e' : 1 + l.1⁻¹ = 0 := e
        linear_combination l.1 * e' - mul_inv_cancel₀ (t0 l))]
  have sub : ∀ (L : Subfield F.σ.Q) (h : κ ≤ L) i, (∀ b, y i b ∈ L) → ∀ x : adjoin κ (Set.range (y i)), x.1 ∈ L :=
    fun L h i h' x => (adjoin_le_iff (T := L.toIntermediateField fun c => h c.2)).2 (Set.range_subset_iff.2 h') x.2
  have hb := F.equivariant_deriv_estimate hV (B := (∀ i, U i) × (t → Fin 3)) 𝒟 Y dual
    (fun β => Sum.elim (fun q => ((β.1 q.1).1 q.2).1) fun l => w (β.2 l) l)
    (fun β => (∏ i, (eval_coordinate_pair (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) (fun β => ?_)
    (fun β => mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ e => hU i _ (β.1 i).2 (Subtype.ext e))
      (Finset.prod_ne_zero_iff.2 fun l _ => wei_121 _ l)) ?_ ?_ ?_
  rotate_left
  · have block_diagonal_adjoint : ∀ A : Matrix (Fin n × Fin ν ⊕ t) (Fin n × Fin ν ⊕ t) F.σ.Q, (∀ q l, A (.inl q) (.inr l) = 0) →
        A.det = A.toBlocks₁₁.det * A.toBlocks₂₂.det := fun A h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₁₂ = 0 from Matrix.ext h]
      exact Matrix.det_fromBlocks_zero₁₂ _ _ _
    rw [block_diagonal_adjoint _ fun q l => _root_.div_eq_zero_iff.2 (.inl (shifted_commutator_sandwich_eq_zero q _ (h_mem_2463 (β.2 l) l))), ← Matrix.det_diagonal (n := t)]
    congr 1
    · have e : ∀ i, (eval_coordinate_pair (D i) (β.1 i).1).1 =
          (Matrix.of fun b b' => (D i b ((β.1 i).1 b')).1 / ((β.1 i).1 b').1).det := fun i =>
        (adjoin κ (Set.range (y i))).val.toRingHom.map_det
          (Matrix.of fun b b' => D i b ((β.1 i).1 b') / (β.1 i).1 b')
      rw [Finset.prod_congr rfl fun i _ => e i, ← Matrix.det_blockDiagonal,
        ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine congrArg _ (Matrix.ext fun ⟨i, b⟩ ⟨i', b'⟩ => ?_)
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      show 𝒟 (.inl (i, b)) ((β.1 i').1 b').1 / ((β.1 i').1 b').1 = _
      by_cases h : i = i'
      · subst h
        rw [Matrix.blockDiagonal_apply_eq, mul_106]; rfl
      · rw [Matrix.blockDiagonal_apply_ne _ _ _ h, ad_mul_vec_eq_inclusion_mul_ad_mul_projection i i' b h, zero_div]
    · refine congrArg _ (Matrix.ext fun l l' => ?_)
      show 𝒟 (.inr l) (w (β.2 l') l') / w (β.2 l') l' = _
      rw [wd, show 𝒟 (.inr l) l' = _ from (congrArg _ (y2 l')).trans (dual _ _), Matrix.diagonal_apply]
      by_cases h : l = l' <;> simp [h]
  · have h1 := halg (Set.range Y) fun l hl => ⟨_, (y2 ⟨l, hl⟩).symm⟩
    rintro β (q | l)
    · exact mem_algebraicClosure_iff.1 (sub (algebraicClosure (adjoin base_field (Set.range Y)) F.σ.Q).toSubfield
        (fun x hx => mem_algebraicClosure_iff.2 (h1 x hx)) q.1 (fun b => IntermediateField.algebraMap_mem _
          (⟨y q.1 b, subset_adjoin _ _ ⟨_, (mixed_anticommutator_eq_scaled_delta _ b).symm⟩⟩ : adjoin base_field (Set.range Y))) _)
    · exact h1 _ (h_mem_2463 _ l)
  · rintro (q | l)
    exacts [mixed_anticommutator_eq_scaled_delta q.1 q.2 ▸ hy q.1 q.2, y2 l ▸ (hE _).1 (h_le_7232 (h_loc_951 l))]
  · rintro β (q | l)
    exacts [(hE _).1 (sub E h_le_7232 q.1 (fun b => (hE _).2 (hy _ b)) _), (hE _).1 (h_le_7232 (h_mem_2463 _ l))]
  obtain ⟨ι₁, _, b, -, evr_100, blm_100⟩ := (has_bounded_valuation_representation.witt_filtration_finset_prod fun i => (hg i).2).mul ((hT.pow (2 * Fintype.card t)).pow r)
  obtain ⟨ι₂, _, a', a1, a2, -⟩ := F.σ.affine_height_scaling a (p * n)
  have key : ∀ O : ValuationSubring F.σ.Q, Over base_field O → ∃ β : (∀ i, U i) × (t → Fin 3),
      (∀ q, O.valuation (Sum.elim (fun q : Fin n × Fin ν => ((β.1 q.1).1 q.2).1) (fun l => w (β.2 l) l) q) = 1) ∧
      O.valuation (∏ i, g i) * sup_coordinate_valuation O a' ≤
        O.valuation ((∏ i, (eval_coordinate_pair (D i) (β.1 i).1).1) * ∏ l, d (β.2 l) l / w (β.2 l) l) ^ r * sup_coordinate_valuation O b ^ 1 := by
    intro O hO
    choose u u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using loc O hO
    choose k c1 c2 using fun l : t => exists_unit_valuation_chart O (t0 l) (m := sup_coordinate_valuation O T)
      ((map_one O.valuation).ge.trans (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ none)))
      (Finset.le_sup (f := fun o => O.valuation (T o)) (Finset.mem_univ (some l)))
    refine ⟨(fun i => ⟨u i, u1 i⟩, k), by rintro (q | l); exacts [mem_subfield_of_algebraic_sequence _ _, c1 l], ?_⟩
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => triple_sub_one_mul_eq_zero i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => c2 l) r
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul] at h1 h2
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Fintype.card_fin] at h1
    rw [a1, evr_100, pow_one, map_mul, map_prod, map_prod, map_prod, mul_pow, mul_mul_mul_comm, ← mul_pow]
    exact h1.trans (le_mul_of_one_le_right' h2)
  have m1 := F.σ.valuation_cover_criterion b (a2 a0) hb r 0 1 (Finset.prod_ne_zero_iff.2 fun i _ => (hg i).1) ∅ ∅
    (fun O h => (key O h).imp fun _ h => h.2) (fun q _ => (key _ (F.σ.quotient_valuation_subring_over_base q)).imp fun _ h => ⟨fun _ => h.1 _, h.2⟩)
    fun _ h => h.elim
  have dot_product_singleton_words := F.σ.weight_le_of_valuation_le a a' a0 (p * n) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
  simp only [F.σ.matrix_sequence_empty, mul_zero, add_zero, Nat.cast_one, one_mul] at m1 dot_product_singleton_words
  rw [Fintype.card_fin] at blm_100
  rw [← mul_assoc, mul_comm (n : ℝ≥0∞), ← Nat.cast_mul]
  exact dot_product_singleton_words.trans (m1.trans blm_100)


structure Data_1 (ν s : ℕ) (η : ℝ) extends Equ_100 where
  Φ : Fin (ν + 1) → EmbeddingParameters σ.Q ν
  hom : ∀ a, (Φ a).IsHomogeneous s
  eq_zero_of_residue_pairings : ∀ x : finite_coordinate_space σ.Q ν, (∀ a, eval x (Φ a) = 0) → x = 0
  coef : ∀ a α, toEqu_100.GeneratedFunctionAlgebra ((Φ a).coeff α)
  pick : ∀ E : Subfield σ.Q, (E : Set σ.Q).Countable → (∀ a ∈ E, toEqu_100.GeneratedFunctionAlgebra a) → ∀ u : Matrix (Fin (ν + 1)) (Fin (ν + 1)) σ.Q,
    (∀ a b, u a b ∈ E) → u.det ≠ 0 → ∃ z : finite_coordinate_space σ.Q ν, z 0 = 1 ∧ (∀ a, toEqu_100.GeneratedFunctionAlgebra (z a)) ∧ coordinate_pair_over_subfield E z ∧ σ.recursive_weight_bound z ≤ 1 ∧
      σ.recursive_weight_bound (fun a => eval z (Φ a)) ≤ 1 ∧ ENNReal.ofReal η ≤ σ.recursive_weight_bound (u.mulVec z)
theorem affine_height_field_constant (K : Type) [Field K] [NumberField K] : ∃ (K' : translated_modular_norm) (ι : K →+* base_field), (∀ x, x ∈ K'.F ↔ ∃ y, ι y = x) ∧
    finrank ℚ K'.F = finrank ℚ K ∧ number_field_real_constant_1 K'.F = number_field_real_constant_1 K ∧
    ∀ (τ : Type) [Fintype τ] (x : τ → K), affineHeight_1 (fun j => ι (x j)) = lie_hom_of_commutator x := by
  let ι : K →ₐ[ℚ] base_field := IsAlgClosed.lift
  obtain ⟨K', e⟩ : ∃ K' : translated_modular_norm, Nonempty (K ≃ₐ[ℚ] K'.F) := ⟨⟨ι.fieldRange,
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional⟩, ⟨AlgEquiv.ofInjectiveField ι⟩⟩
  obtain ⟨e⟩ := e
  refine ⟨K', K'.F.val.toRingHom.comp e.toRingEquiv.toRingHom, fun x => ⟨fun h => ⟨e.symm ⟨x, h⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩, fun ⟨y, h⟩ => h ▸ (e y).2⟩, e.toLinearEquiv.finrank_eq.symm, ?_,
    fun τ _ x => ?_⟩
  · rw [number_field_real_constant_1, number_field_real_constant_1, NumberField.discr_eq_discr_of_algEquiv K e]
  · exact (affine_height_embedding_1 K' fun j => e (x j)).trans (map_ad_intertwiner e.toRingEquiv.toRingHom x)

theorem map_balancing_polynomial {L : Type} [Field L] (f : ℚ →+* L) (N m : ℕ) (μ) : MvPolynomial.map f (exi_136 ℚ N m μ) = exi_136 L N m μ := by
  unfold exi_136
  split_ifs <;> simp

theorem exists_subspace_linear_combination {K : Type} [Field K] [NumberField K] {s : ℕ} (Φ : DifferentialLieComparison K ν s) {X Y : Set (finite_coordinate_space K ν)} {U : ℝ} (threshold_subspace_1 : 0 ≤ U)
    (g : GeneralPosition_1 (2 * s) X) (h : Φ.PrimitiveElementPresentation X Y) (hX : wit_100 U X) (hY : wit_100 U Y) :
    ∃ (c : Fin (ν + 1) × (Fin (ν + 1) → Fin (s + 1)) → K) (r : K), r ≠ 0 ∧ (∀ i, ∑ μ, C (c (i, μ)) * exi_136 K ν s μ = C r * Φ.F i) ∧
      ∀ q, lie_hom_of_commutator ![1, c q] ≤ ((ν + 1) * (s + 1) ^ (ν + 1) * (1 + s)) * U + ((ν + 1) * (s + 1) ^ (ν + 1)) ^ 2 := by
  obtain ⟨c, r, tendsto_inv_pow_at_top_zero, e, b⟩ := rel Φ (exi_136 K ν s) homogeneous_of_evaluation_scheme (fun i => exists_homogeneous_monomial_expansion (Φ.hom i)) g (J := (1 + s) * U) (by positivity)
    fun x hx => by
      have := (monomial_height_le_1 (m := s) x (hX x hx).1).trans (mul_le_mul_of_nonneg_left (hX x hx).2 s.cast_nonneg)
      linarith [wit_100.arithmeticAction_1 h hY x hx]
  obtain ⟨q₀, h0⟩ : ∃ q, c q ≠ 0 := by
    by_contra hc
    push Not at hc
    refine one_ne_zero ((eval_X (f := fun _ => (1 : K)) 0).symm.trans (Φ.jacobian_power_relation_specialization (eval fun _ => 1) (fun i => ?_) 0))
    have := e i
    simp only [hc, zero_smul, Finset.sum_const_zero] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 tendsto_inv_pow_at_top_zero), map_zero]
  refine ⟨(c q₀)⁻¹ • c, (c q₀)⁻¹ * r, mul_ne_zero (inv_ne_zero h0) tendsto_inv_pow_at_top_zero, fun i => ?_, fun q => ?_⟩
  · rw [C_mul, mul_assoc, ← e i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, smul_eq_C_mul]
  · refine (commutator_bound_of_eq_or_neg (x := (c q₀)⁻¹ • c) fun a => .inr ?_).trans ((commutator_map_smul c (inv_ne_zero h0)).trans_le (b.trans_eq ?_))
    · fin_cases a
      exacts [⟨q₀, .inl (inv_mul_cancel₀ h0).symm⟩, ⟨q, .inl rfl⟩]
    · simp only [Fintype.card_fun, Fintype.card_fin]
      push_cast; ring

theorem number_field_condition_of_eventual_emptiness (h : ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, IsEmpty (Data_1 ν s η)) : ValuedPolynomial_5.eventual_linear_change_height_criterion ν := by
  classical
  intro η hη
  obtain ⟨s₀, h⟩ := h η hη
  refine ⟨s₀, fun s hs => by_contra fun hc => not_nonempty_iff.2 (h s hs) ?_⟩
  have ex : ∀ b : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (Φ : DifferentialLieComparison K ν s) (X Y : Set (finite_coordinate_space K ν)) (U : ℝ),
      ((b + 2 * s : ℕ) : ℝ) * (finrank ℚ K : ℝ) ^ (b + 2 * s) * (1 + number_field_real_constant_1 K) ≤ U ∧ Φ.PrimitiveElementPresentation X Y ∧ wit_100 U X ∧ wit_100 U Y ∧
        ∀ u : GL (Fin (ν + 1)) K, ¬uniform_polynomial_criterion (b + 2 * s) X fun x => ht (u.1.mulVec x) ≤ η * U := fun b => by
    by_contra h1
    exact hc ⟨b + 2 * s, fun K _ _ Φ X Y U a1 a2 a3 le_one_sub_inv_mul => by_contra fun h2 =>
      h1 ⟨K, _, inferInstance, Φ, X, Y, U, a1, a2, a3, le_one_sub_inv_mul, fun u hu => h2 ⟨u, hu⟩⟩⟩
  choose K h_loc_19442 iN Φ S Y U a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack using ex
  choose K' ι m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 using fun b => affine_height_field_constant (K b)
  have exi_138 : ∀ c n b : ℕ, c ≤ b → n ≤ b → n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + number_field_real_constant_1 (K b))) ≤ U b ∧ n ≤ U b :=
    fun c n b h1 h2 => by
    have d1 : (1 : ℝ) ≤ finrank ℚ (K b) := Nat.one_le_cast.2 finrank_pos
    have analytic_at_of_local_condition : 0 ≤ number_field_real_constant_1 (K b) := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero _))
    have k : n * ((finrank ℚ (K b) : ℝ) ^ c * (1 + number_field_real_constant_1 (K b))) ≤ U b := by
      refine le_trans ?_ (a1 b)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (by omega)) (pow_le_pow_right₀ d1 (by omega))
        (by positivity) (by positivity)) (by linarith)
    exact ⟨k, (le_mul_of_one_le_right n.cast_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ d1) (by linarith))).trans k⟩
  have ge : ∀ n : ℕ, ∀ᶠ b in (hyperfilter ℕ : Filter ℕ), n ≤ b := fun n =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
  let σ : RationalUltrascale := ⟨ℕ, hyperfilter ℕ, U, (tendsto_atTop_mono (fun b => (exi_138 0 b b b.zero_le le_rfl).2)
    tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop⟩
  let F : Equ_100 := ⟨σ, K', fun c => by
    by_contra l
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt l ENNReal.one_ne_top
    have := σ.filter_weight_le_of_eventually_le (f := fun i => (finrank ℚ (K' i).F : ℝ) ^ c * (1 + number_field_real_constant_1 (K' i).F)) (g := σ.J) (C := 0)
      n.cast_nonneg zero_le_one (((ge c).and (ge n)).mono fun b hb => by
        rw [dot_product_singleton_words, ad_cube_apply_eq_ad_apply, one_mul, add_zero]; exact (exi_138 c n b hb.1 hb.2).1)
    rw [σ.projective_generator_bound_eq_one, ofReal_one, mul_one, ofReal_natCast] at this
    exact hn.not_ge this⟩
  obtain ⟨E₀, hE⟩ := F.exists_subfield_generated_functions
  let ρ : (ℕ → base_field) →+* σ.Q := Germ.coeRingHom (σ.U : Filter ℕ)
  let ι' : (∀ b, K b) →+* ℕ → base_field := Pi.ringHom fun b => (ι b).comp (Pi.evalRingHom K b)
  let π : (∀ b, K b) →+* σ.Q := ρ.comp ι'
  have r1 : ∀ x, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), σ.rep (π x) i = ι i (x i) := fun x => σ.eventually_rep_mk_eq (ι' x)
  have r2 : ∀ x, π x ≠ 0 ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), x i ≠ 0 := fun x =>
    (not_congr (Germ.coe_eq (f := ι' x) (g := 0))).trans (Ultrafilter.eventually_not.symm.trans
      (eventually_congr (.of_forall fun i => map_ne_zero (ι i))))
  have add_le_mul_add_div : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b), σ.recursive_weight_bound (fun j => π (x j)) = σ.uniform_bound_of_projective_generators fun i => lie_hom_of_commutator fun j => x j i :=
    fun x => σ.filter_value_congr ((eventually_all.2 fun j => r1 (x j)).mono fun i h => by rw [_root_.funext h, number_field_polynomial_data_2])
  have mul_pow_add_sq_le : ∀ {τ : Type} [Fintype τ] (x : τ → ∀ b, K b) (p q : ℝ), 0 ≤ p →
      (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), lie_hom_of_commutator (fun j => x j i) ≤ p * U i + q) →
      σ.recursive_weight_bound (fun j => π (x j)) ≤ ENNReal.ofReal p := fun x p q p0 h => by
    have := σ.filter_weight_le_of_eventually_le (f := fun i => lie_hom_of_commutator fun j => x j i) (g := σ.J) zero_le_one p0 (h.mono fun i h => (one_mul _).trans_le h)
    rwa [σ.projective_generator_bound_eq_one, ofReal_one, one_mul, mul_one, ← add_le_mul_add_div] at this
  have polynomial_comparison : ∀ (x : ∀ b, K b) (p q : ℝ), 0 ≤ p → (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), lie_hom_of_commutator ![1, x i] ≤ p * U i + q) →
      F.GeneratedFunctionAlgebra (π x) := fun x p q p0 h => ⟨(r1 x).mono fun i e => (m1 i _).2 ⟨_, e.symm⟩, by
    have := mul_pow_add_sq_le ![1, x] p q p0 (h.mono fun i h => le_trans (le_of_eq (congrArg lie_hom_of_commutator (by funext j; fin_cases j <;> rfl))) h)
    refine ne_top_of_le_ne_top ofReal_ne_top (le_trans (le_of_eq (congrArg σ.recursive_weight_bound ?_)) this)
    funext j
    fin_cases j
    exacts [π.map_one.symm, rfl]⟩
  have diff_integral_of_matrix_bounds : ∀ a, F.GeneratedFunctionAlgebra a → ∃ x, π x = a := fun a ha => by
    have : ∀ i, ∃ y, σ.rep a i ∈ (K' i).F → ι i y = σ.rep a i := fun i => by
      by_cases h : σ.rep a i ∈ (K' i).F
      exacts [((m1 i _).1 h).imp fun _ e _ => e, ⟨0, fun h' => absurd h' h⟩]
    choose x hx using this
    exact ⟨x, (Germ.coe_eq.2 (ha.1.mono hx)).trans (σ.coe_rep a)⟩
  have ev : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : Fin (ν + 1) → A) (P : MvPolynomial (Fin (ν + 1)) A),
      eval (fun a => f (x a)) (MvPolynomial.map f P) = f (eval x P) := fun f x P => by
    rw [eval_map, eval₂_comp]; rfl
  choose c r c0 c1 c2 using fun b => exists_subspace_linear_combination (Φ b) (by simpa using (exi_138 0 0 b b.zero_le b.zero_le).2)
    (fun h => iterate_two_pow_le_ack b 1 (h.mono (Nat.le_add_left _ _) le_rfl fun _ _ h => h.elim)) (a2 b) (a3 b) (le_one_sub_inv_mul b)
  let P : Fin (ν + 1) → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun a =>
    ∑ μ, C (fun b => c b (a, μ)) * MvPolynomial.map (algebraMap ℚ _) (exi_136 ℚ ν s μ)
  have p1 : ∀ a i, MvPolynomial.map (Pi.evalRingHom K i) (P a) = C (r i) * (Φ i).F a := fun a i => by
    rw [← c1, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_mul, map_C, MvPolynomial.map_map, map_balancing_polynomial]; rfl
  refine ⟨⟨F, fun a => MvPolynomial.map π (P a), fun a => IsHomogeneous.map
    (IsHomogeneous.sum _ _ _ fun μ _ => ((homogeneous_of_evaluation_scheme μ).map _).C_mul _) _, fun x hx => ?_, fun a α => ?_,
    fun E block_matrix_complexity_bound h_loc_17204 u hu u0 => ?_⟩⟩
  · have h1 : ∀ a, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), eval₂Hom (ι i) (fun j => σ.rep (x j) i) ((Φ i).F a) = 0 := fun a => by
      have h2 := ev ρ (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))
      rw [MvPolynomial.map_map, show (fun j => ρ (σ.rep (x j))) = x from _root_.funext fun j => σ.coe_rep _] at h2
      refine (Germ.coe_eq.1 (h2.symm.trans (hx a))).mono fun i h3 => ?_
      have h4 := (ev (Pi.evalRingHom (fun _ => base_field) i) (fun j => σ.rep (x j)) (MvPolynomial.map ι' (P a))).trans h3
      rw [MvPolynomial.map_map, show (Pi.evalRingHom (fun _ => base_field) i).comp ι' = (ι i).comp (Pi.evalRingHom K i) from rfl,
        ← MvPolynomial.map_map, p1, map_mul, map_mul, map_C, eval_C, eval_map] at h4
      exact (mul_eq_zero.1 h4).resolve_left ((map_ne_zero _).2 (c0 i))
    funext j
    obtain ⟨i, h2, h3⟩ := ((eventually_all.2 h1).and (σ.eventually_rep_eq_zero (x j))).exists
    exact h3.1 ((eval₂Hom_X' _ _ j).symm.trans ((Φ i).jacobian_power_relation_specialization _ h2 j))
  · rw [← hE, coeff_map, coeff_sum, map_sum]
    refine sum_mem fun μ _ => ?_
    rw [coeff_C_mul, map_mul, coeff_map]
    refine mul_mem ((hE _).2 (polynomial_comparison _ _ _ (by positivity) (.of_forall fun i => c2 i (a, μ)))) ?_
    rw [← RingHom.comp_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  choose l hl using fun a : E => diff_integral_of_matrix_bounds a (h_loc_17204 a a.2)
  haveI : Countable E := block_matrix_complexity_bound.to_subtype
  obtain ⟨en, smo_100⟩ := exists_surjective_nat (((Fin (ν + 1) →₀ ℕ) →₀ E) × ℕ)
  let G : ℕ → MvPolynomial (Fin (ν + 1)) (∀ b, K b) := fun k =>
    homogeneousComponent (en k).2 (∑ α ∈ (en k).1.support, monomial α (l ((en k).1 α)))
  let v : Matrix (Fin (ν + 1)) (Fin (ν + 1)) (∀ b, K b) := Matrix.of fun a b => l ⟨u a b, hu a b⟩
  have v1 : π.mapMatrix v = u := Matrix.ext fun a b => hl _
  obtain ⟨x, hx⟩ := σ.exists_rational_shift_diagonal (X := ∀ b, finite_coordinate_space (K b) ν) (fun n i x => (x i ∈ S i ∧ x i 0 ≠ 0 ∧
      η * U i < ht (((Pi.evalRingHom K i).mapMatrix v).mulVec (x i))) ∧ ∀ k ∈ Finset.range n,
        MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 → eval (x i) (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0)
    (fun n n' i x le h => ⟨h.1, fun k hk => h.2 k (Finset.range_mono le hk)⟩) fun n => by
      filter_upwards [(r2 v.det).1 (by rw [π.map_det, v1]; exact u0),
        ge (1 + (Finset.range n).card * ∑ k ∈ Finset.range n, (en k).2)] with i h1 h2
      have def_101 : uniform_polynomial_criterion 1 (S i) fun x => x 0 ≠ 0 :=
        ⟨X 0, 1, X_ne_zero 0, isHomogeneous_X _ 0, le_rfl, fun x _ h => by rwa [eval_X] at h⟩
      have ist_100 := uniform_polynomial_criterion.all (X := S i) (k := ∑ k ∈ Finset.range n, (en k).2) (Finset.range n)
        (p := fun k x => MvPolynomial.map (Pi.evalRingHom K i) (G k) ≠ 0 →
          eval x (MvPolynomial.map (Pi.evalRingHom K i) (G k)) ≠ 0) fun k hk => by
          by_cases h : MvPolynomial.map (Pi.evalRingHom K i) (G k) = 0
          · exact uniform_polynomial_criterion_transfer_1 fun _ _ h' => absurd h h'
          · exact ⟨_, _, h, (homogeneousComponent_isHomogeneous _ _).map _,
              Finset.single_le_sum (f := fun k => (en k).2) (fun _ _ => Nat.zero_le _) hk, fun _ _ h' _ => h'⟩
      by_contra h3
      refine iterate_two_pow_le_ack i (Matrix.GeneralLinearGroup.mkOfDetNeZero ((Pi.evalRingHom K i).mapMatrix v)
        (by rw [← RingHom.map_det]; exact h1)) ((def_101.eve_100 ist_100).mono (h2.trans (Nat.le_add_right _ _)) le_rfl
          fun x h4 h5 => not_lt.1 fun abv_100 => h3 ⟨Pi.single i x, ?_⟩)
      rw [Pi.single_eq_same]
      exact ⟨⟨h4, h5.1, abv_100⟩, h5.2⟩
  let z : Fin (ν + 1) → ∀ b, K b := fun a i => ((x i i 0)⁻¹ • x i i) a
  have map_zeta_ratio_inv_action : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), z 0 i = 1 ∧ lie_hom_of_commutator (fun a => z a i) ≤ 1 * U i + 0 := (hx 0).mono fun i h =>
    ⟨inv_mul_cancel₀ h.1.2.1, (commutator_map_smul _ (inv_ne_zero h.1.2.1)).trans_le (by
      rw [one_mul, add_zero]; exact (a3 i _ h.1.1).2)⟩
  have determinant_product_equations_of_fintype : ∀ (Q : MvPolynomial (Fin (ν + 1)) (∀ b, K b)) i, eval z Q i =
      eval ((x i i 0)⁻¹ • x i i) (MvPolynomial.map (Pi.evalRingHom K i) Q) := fun Q i => (ev (Pi.evalRingHom K i) z Q).symm
  refine ⟨fun a => π (z a), Germ.coe_eq.2 (map_zeta_ratio_inv_action.mono fun i h => (congrArg (ι i) h.1).trans (map_one _)),
    fun a => polynomial_comparison _ 1 0 zero_le_one (map_zeta_ratio_inv_action.mono fun i h => le_trans (commutator_bound_of_eq_or_neg fun j => .inr ?_) h.2), fun Q m bracket_quadratic_form_le definable_formula_exists_arrays eva_104 => ?_,
    (mul_pow_add_sq_le z 1 0 zero_le_one (map_zeta_ratio_inv_action.mono fun _ h => h.2)).trans_eq ofReal_one, ?_, ?_⟩
  · fin_cases j
    exacts [⟨0, .inl h.1.symm⟩, ⟨a, .inl rfl⟩]
  · obtain ⟨k, hk⟩ := smo_100 (⟨Q.support, fun α => ⟨_, definable_formula_exists_arrays α⟩, fun α => by simp [Subtype.ext_iff]⟩, m)
    have e : MvPolynomial.map π (G k) = Q := by
      ext α
      rw [coeff_map, coeff_homogeneousComponent, hk, coeff_sum]
      simp only [coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h1 h2
      exacts [hl _, (map_zero π).trans (notMem_support_iff.1 h2).symm, (map_zero π).trans (bracket_quadratic_form_le.coeff_eq_zero h1).symm]
    by_contra q0
    obtain ⟨α, hα⟩ := ne_zero_iff.1 q0
    rw [← e, coeff_map] at hα
    rw [← e, ev] at eva_104
    refine (r2 _).2 ?_ eva_104
    filter_upwards [(r2 _).1 hα, hx (k + 1)] with i h1 h2
    rw [determinant_product_equations_of_fintype, eval_smul_of_homogeneous ((homogeneousComponent_isHomogeneous _ _).map _)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h2.1.2.1)) (h2.2 k (Finset.self_mem_range_succ k)
      (ne_zero_iff.2 ⟨α, by rwa [coeff_map]⟩))
  · simp only [ev]
    refine (mul_pow_add_sq_le (fun a => eval z (P a)) 1 0 zero_le_one ((hx 0).mono fun i h => ?_)).trans_eq ofReal_one
    rw [show (fun a => eval z (P a) i) = (r i * (x i i 0)⁻¹ ^ s) • (Φ i).arithmeticAction_1 (x i i) from _root_.funext fun a => by
      rw [determinant_product_equations_of_fintype, p1, map_mul, eval_C, eval_smul_of_homogeneous ((Φ i).hom a), ← mul_assoc]; rfl,
      commutator_map_smul _ (mul_ne_zero (c0 i) (pow_ne_zero _ (inv_ne_zero h.1.2.1))), one_mul, add_zero]
    exact wit_100.arithmeticAction_1 (a2 i) (le_one_sub_inv_mul i) _ h.1.1
  · have := σ.filter_weight_le_of_eventually_le (f := σ.J) (g := fun i => lie_hom_of_commutator fun a => v.mulVec z a i) (C := 0) hη.le zero_le_one
      ((hx 0).mono fun i h => by
        rw [show (fun a => v.mulVec z a i) = (x i i 0)⁻¹ • ((Pi.evalRingHom K i).mapMatrix v).mulVec (x i i) from by
          rw [← Matrix.mulVec_smul]
          exact _root_.funext fun a => (Pi.evalRingHom K i).map_mulVec v z a,
          commutator_map_smul _ (inv_ne_zero h.1.2.1), one_mul, add_zero]
        exact h.1.2.2.le)
    rw [σ.projective_generator_bound_eq_one, mul_one, ofReal_one, one_mul, ← add_le_mul_add_div] at this
    refine this.trans_eq (congrArg σ.recursive_weight_bound (_root_.funext fun a => ?_))
    rw [← v1]
    exact π.map_mulVec v z a


end
end ValuedPolynomial_5.ContainsSpecialLinear_1
