module
public import P.FiniteSetLogBound_M32997
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101.number_field_polynomial_log_estimate
open MvPolynomial w_arith.V.EffectiveForm_1

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem prime_window_dominates_doubling {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 * b ≤ (b + 2) ^ 2 := by nlinarith
  exact (h2.trans h1).trans (hG.2 b)

theorem iterate_le_iterate_of_le_2 {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (Function.id_le_iterate_of_id_le (fun x => prime_power_window_bounds_1 hG x) k b'))

theorem exceptional_mono_1 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, hz⟩

theorem alg_111 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx

theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using bombieri_lang_height_conjecture_1.bounded_int_const (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem aeval_map_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (t : σ → A)
    (Q : MvPolynomial σ ℤ) : aeval (fun i => φ (t i)) Q = φ (aeval t Q) :=
  (comp_aeval_apply t φ.toIntAlgHom Q).symm

theorem alg_108 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : Alg_102 g y x) : Alg_102 g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H
      = aeval (fun o : Option τ => φ (o.elim x y)) H := by
        refine congrArg (fun t => aeval t H) (funext fun o => ?_); cases o <;> rfl
    _ = 0 := by rw [aeval_map_int, hz, map_zero]

theorem specialize_mv_polynomial {K F σ : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (t : σ → K) (ht : ∀ i, t i ∈ z.A)
    (Q : MvPolynomial σ ℤ) : aeval t Q ∈ z.A ∧ z.val (aeval t Q) = aeval (fun i => z.val (t i)) Q := by
  let t' : σ → z.A := fun i => ⟨t i, ht i⟩
  have h1 : z.A.subtype (aeval t' Q) = aeval t Q := (aeval_map_int z.A.subtype t' Q).symm
  have com_102 : ∀ a : z.A, z.val a = z.φ a := fun a => by
    simp [FieldValuedPoint.val, a.2]
  refine ⟨h1 ▸ (aeval t' Q).2, ?_⟩
  rw [← h1, show z.A.subtype (aeval t' Q) = ((aeval t' Q : z.A) : K) from rfl, com_102, ← aeval_map_int]
  exact congrArg (fun t => aeval t Q) (funext fun i => (com_102 (t' i)).symm)

theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  simpa using (specialize_mv_polynomial z (fun i : Empty => i.elim) (fun i => i.elim) 0).2

theorem option_elim_comp_sum {σ S : Type} (s : σ → S) (y : S) :
    (fun o : Option σ => o.elim y s) ∘ (Sum.elim some fun _ : Unit => none) = Sum.elim s fun _ => y := by
  funext j
  rcases j with k | ⟨⟩ <;> rfl

theorem eval_map_option_equiv_left_eq_aeval {σ S : Type} [CommRing S] (s : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ R).map (aeval s).toRingHom).eval x = aeval (fun o => o.elim x s) R := by
  rw [Polynomial.eval_map]
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp_all [Polynomial.eval₂_add]
  | mul_X p n hp => cases n <;> simp_all [optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem option_equiv_partial_derivative {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n <;> simp [hp, Derivation.leibniz, pderiv_X, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul] <;> ring

theorem pderiv_specialization_1 {σ μ F : Type} [Field F] (a : σ → F) (i l : μ) (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    pderiv l (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim (fun k => C (a k)) fun _ => X i) (pderiv (.inr ()) Q) * pderiv l (X i : MvPolynomial μ F) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p n hp =>
    rcases n with k | ⟨⟩
    · simp [hp, Derivation.leibniz, pderiv_X]
      ring
    · simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> ring

theorem aeval_aeval_sum {σ μ F : Type} [Field F] (a : σ → F) (i : μ) (x : μ → F)
    (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    aeval x (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim a fun _ => x i) Q := by
  refine ((aeval_map_int (aeval x : MvPolynomial μ F →ₐ[F] F).toRingHom
    (Sum.elim (fun k => C (a k)) fun _ => X i) Q).symm.trans ?_)
  refine congrArg (fun t => aeval t Q) (funext fun j => ?_)
  rcases j with k | ⟨⟩ <;> simp

end w_arith.V.EffectiveHeightBounds.Moc_101.number_field_polynomial_log_estimate

namespace w_arith.V.EffectiveHeightBounds.Moc_101
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound.Moc_101 w_arith.V.EffectiveHeightBounds.HeightTransfer_1
  w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality w_arith.V.EffectiveHeightBounds.Moc_101.number_field_polynomial_log_estimate
open Fintype (card)

theorem polynomial_evaluation : polynomial_evaluation_condition_6 := by
  intro dual ext lift G G' hGG' exists_bihomogeneous_coordinates root X g μ F _ _ _ x f hX hf scaled_root_bound hμ
  classical
  have hG := hGG'.1
  obtain ⟨-, h_loc_22492, -, -, har_101, -, -, -, h_loc_23042, -⟩ := exists_bihomogeneous_coordinates
  obtain ⟨hind, -, htop, hcard, hcs, hws, hTs⟩ := hX
  obtain ⟨h_loc_24499, h_lt_62, h_mem_380⟩ := X.mem
  let z₀ : FieldValuedPoint X.K F := ⟨X.z.A, (Rat.castHom F).comp X.z.φ⟩
  have hz₀ : ∀ y, z₀.val y = (X.z.val y : F) := by
    intro y
    by_cases hy : y ∈ X.z.A
    · simp [FieldValuedPoint.val, hy, z₀]
    · simp [FieldValuedPoint.val, hy, z₀]
  have h_mem_1736 : Subfield.closure (z₀.A : Set X.K) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have ha : a ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
    have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ Subfield.closure (X.z.A : Set X.K) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
      · rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · exact Subfield.subset_closure (h_loc_24499 k)
      · exact Subfield.subset_closure (h_lt_62 k)
    exact hle ha
  let ρ : μ → MvPolynomial (X.ι ⊕ μ) ℤ := fun l => rename (Sum.map id fun _ => l) (f l)
  have h_loc_8774 : ∀ l, subst (z₀.val ∘ X.w) (ρ l) =
      aeval (Sum.elim (fun k => C (z₀.val (X.w k))) fun _ => MvPolynomial.X l) (f l) := by
    intro l
    simp only [subst, ρ, aeval_rename]
    refine congrArg (fun t => aeval t (f l)) (funext fun j => ?_)
    rcases j with k | ⟨⟩ <;> rfl
  have het : polynomial_coordinate_family_condition (∅ : Finset μ) (fun i => subst (z₀.val ∘ X.w) (ρ i)) x := by
    refine ⟨fun i _ => ?_, fun v _ wed_100 => ?_⟩
    · beta_reduce
      rw [h_loc_8774, aeval_aeval_sum]
      simpa only [hz₀] using (scaled_root_bound i).1
    · funext i
      have h := wed_100 i (Finset.notMem_empty i)
      simp only [h_loc_8774, pderiv_specialization_1, map_mul, pderiv_X] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)] at h
      simp only [Pi.single_eq_same, map_one, mul_one, aeval_aeval_sum, hz₀] at h
      exact (mul_eq_zero.1 h).resolve_right (scaled_root_bound i).2
  obtain ⟨K₁, _, _, x', z, hloc, h_arg_401, hx', hrel, -, hadj⟩ :=
    lift X.K F X.ι μ z₀ X.w ∅ ρ x h_lt_62 h_mem_1736 het
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap X.K K₁).injective
  have h_mem_757 : ∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = (X.z.val y : F) :=
    fun y hy => ⟨(h_arg_401 y hy).1, (h_arg_401 y hy).2.trans (hz₀ y)⟩
  have h_loc_22248 : ∀ l, aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => x' l) (f l) = 0 := by
    intro l
    have h := hrel l (Finset.notMem_empty l)
    simp only [ρ, aeval_rename] at h
    exact (congrArg (fun t => aeval t (f l)) (funext fun j => by rcases j with k | ⟨⟩ <;> rfl)).trans h
  let W : μ → Polynomial (MvPolynomial X.ι ℤ) := fun l =>
    optionEquivLeft ℤ X.ι (rename (Sum.elim some fun _ => none) (f l))
  have hW : ∀ l, height_polynomial_bound g (W l) := fun l =>
    bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 (bombieri_lang_height_conjecture_1.bounded_rename_of_le (hf l) _)
  have he : Function.Injective (Sum.elim some fun _ => none : X.ι ⊕ Unit → Option X.ι) := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;> simp_all
  have hpd : ∀ Q : MvPolynomial (X.ι ⊕ Unit) ℤ, pderiv none (rename (Sum.elim some fun _ => none) Q) =
      rename (Sum.elim some fun _ => none) (pderiv (.inr ()) Q) := fun Q => pderiv_rename he (Sum.inr ()) Q
  let P : μ → Polynomial K₁ := fun l => (W l).map (aeval fun k => algebraMap X.K K₁ (X.w k)).toRingHom
  have h_loc_20946 : ∀ l y, (P l).eval y = aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (f l) := by
    intro l y
    rw [eval_map_option_equiv_left_eq_aeval, aeval_rename, option_elim_comp_sum]
  have h_loc_5666 : ∀ l y, (P l).derivative.eval y =
      aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (pderiv (.inr ()) (f l)) := by
    intro l y
    rw [Polynomial.derivative_map, ← option_equiv_partial_derivative, hpd, eval_map_option_equiv_left_eq_aeval, aeval_rename,
      option_elim_comp_sum]
  have h_loc_11953 : ∀ l (j : X.ι ⊕ Unit), Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j ∈ z.A := by
    intro l j
    rcases j with k | ⟨⟩
    exacts [(h_mem_757 _ (h_lt_62 k)).1, (hx' l).1]
  have h_loc_10234 : ∀ l, (fun j : X.ι ⊕ Unit => z.val (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j)) =
      Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l := by
    intro l
    funext j
    rcases j with k | ⟨⟩
    exacts [(h_mem_757 _ (h_lt_62 k)).2, (hx' l).2]
  have hP : ∀ l, P l ≠ 0 := by
    intro l h0
    have h1 := h_loc_5666 l (x' l)
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at h1
    have h2 := (specialize_mv_polynomial z _ (h_loc_11953 l) (pderiv (.inr ()) (f l))).2
    rw [← h1, place_val_zero, h_loc_10234] at h2
    exact (scaled_root_bound l).2 h2.symm
  let P₀ : μ → Polynomial X.K := fun l => (W l).map (aeval X.w).toRingHom
  have h_loc_12602 : ∀ l, (P₀ l).map (algebraMap X.K K₁) = P l := by
    intro l
    simp only [P₀, P, Polynomial.map_map]
    exact congrArg (fun φ => (W l).map φ) (RingHom.ext fun q => (aeval_map_int _ X.w q).symm)
  have h_loc_20942 : ∀ l, IsAlgebraic X.K (x' l) := by
    intro l
    refine ⟨P₀ l, fun h => hP l ?_, ?_⟩
    · rw [← h_loc_12602, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, h_loc_12602, h_loc_20946]
      exact h_loc_22248 l
  let E₁ : FinitelyIndexedField := @FinitelyIndexedField.mk K₁ _ _ (Fin X.m ⊕ Fin X.s) _ (algebraMap X.K K₁ ∘ X.y)
    (hind.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective)
  have h_loc_573 : ∀ k, Alg_102 g E₁.y (algebraMap X.K K₁ (X.w k)) := fun k => alg_108 _ (hws k)
  have h_le_3059 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have h_loc_640 : ∀ l, Alg_102 (G (G g)) E₁.y (x' l) := by
    intro l
    refine root E₁ (G g) (P l) (x' l) (h_le_3059.trans (prime_power_window_bounds_1 hG g)) (hP l)
      (Polynomial.natDegree_map_le.trans ((hW l).1.trans (prime_power_window_bounds_1 hG g))) (fun k => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact (h_loc_22492 E₁ g X.ι).1 (fun k => algebraMap X.K K₁ (X.w k)) _ h_loc_573
        ⟨(W l).coeff k, 1, (hW l).2 k, bounded_of_variable_or_constant g, by simp, by simp⟩
    · rw [h_loc_20946]
      exact h_loc_22248 l
  have h_loc_17598 : Algebra.IsAlgebraic X.K K₁ := by
    have h1 := IntermediateField.isAlgebraic_adjoin (K := X.K) (S := Set.range x') (by
      rintro _ ⟨l, rfl⟩
      exact (h_loc_20942 l).isIntegral)
    refine ⟨fun a => ?_⟩
    have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_iff.1 (h1.isAlgebraic ⟨a, ha⟩)
  let T₁ : Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.T
  have hb₀ : IsTranscendenceBasis X.κ T₁ := X.basis.algebraMap_comp
  let κ₁ : IntermediateField ℚ K₁ := X.κ.map (algebraMap X.K K₁).toRatAlgHom
  have hκ₁ : ∀ y ∈ X.κ, algebraMap X.K K₁ y ∈ κ₁ := fun y hy => ⟨y, hy, rfl⟩
  let φ : X.κ →+* κ₁ :=
    ((algebraMap X.K K₁).comp (algebraMap X.κ X.K)).codRestrict κ₁ fun y => hκ₁ y y.2
  let : Algebra X.κ κ₁ := φ.toAlgebra
  have : IsScalarTower X.κ κ₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul X.κ κ₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.injective
  have : Algebra.IsIntegral X.κ κ₁ := by
    refine ⟨fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := w.2
    have : φ ⟨y, hy⟩ = w := Subtype.ext hyw
    rw [← this]
    exact isIntegral_algebraMap
  have hb₁ : IsTranscendenceBasis κ₁ T₁ := (Algebra.IsIntegral.isTranscendenceBasis_iff X.κ κ₁).1 hb₀
  obtain ⟨D, h_loc_17076, h_le_2598⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have ring_hom_ext_of_surjective_mod : ∀ a y, D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun y hy => by
        simp [X.vertical a y hy, h_loc_17076 a _ (hκ₁ y hy)]) fun b => by
        have := h_le_2598 a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro y
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d y) h0
    simpa [sub_eq_zero] using this
  let 𝒯 : Tow_100 X.K K₁ X.s :=
    { κ := X.κ, T := X.T, basis := X.basis, is_algebraic_of_is_integral_adjoin := h_loc_17598, D := D,
      vertical := fun a y hy => h_loc_17076 a _ (hκ₁ y hy), dual := h_le_2598 }
  have hgen : ∀ e ≥ g, Exceptional_1 (G' e) (X.z.val ∘ X.y) ∨ point_complexity_bound e (algebraMap X.K K₁ ∘ X.y) z := by
    intro e he
    refine or_iff_not_imp_left.2 fun eva_108 f₁ hf₁ => ?_
    let ω : (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) → K₁ :=
      Sum.elim (Sum.elim (fun k => algebraMap X.K K₁ (X.c k)) fun k => algebraMap X.K K₁ (X.w k))
        (Sum.elim (fun i => algebraMap X.K K₁ (X.T i)) x')
    let IsTerm : Fin X.m ⊕ Fin X.s → (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) :=
      Sum.elim (fun k => .inl (.inl (X.j k))) fun i => .inr (.inl i)
    have h_loc_22282 : ω ∘ IsTerm = E₁.y := by
      funext i
      rcases i with k | i <;> rfl
    have h_mem_1961 : ∀ i, ω i ∈ z.A := by
      rintro ((k | k) | (i | l))
      exacts [(h_mem_757 _ (h_loc_24499 k)).1, (h_mem_757 _ (h_lt_62 k)).1, (h_mem_757 _ (h_mem_380 i)).1, (hx' l).1]
    have hK : ∀ y : X.K, algebraMap X.K K₁ y ∈ gen ω := by
      intro y
      have hy : y ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
      have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ (gen ω).toSubfield.comap (algebraMap X.K K₁) := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
        · change algebraMap X.K K₁ (algebraMap ℚ X.K q) ∈ gen ω
          rw [← RingHom.comp_apply, eq_ratCast]
          exact SubfieldClass.ratCast_mem _ q
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inl k), rfl⟩
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inr k), rfl⟩
      exact hle hy
    have h_loc_7514 : gen ω = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have hle : (IntermediateField.adjoin X.K (Set.range x')).toSubfield ≤ (gen ω).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨y, rfl⟩ | ⟨l, rfl⟩)
        · exact hK y
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inr (.inr l), rfl⟩
      have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
      exact hle ha
    have hL : g ≤ G (G e) := he.trans ((prime_power_window_bounds_1 hG e).trans (prime_power_window_bounds_1 hG _))
    have extended_function_family : E₁.Inv_100 (G (G e)) ω := by
      refine ⟨h_le_3059.trans hL, ?_, ?_⟩
      · simp only [Fintype.card_sum]
        have h1 := prime_window_dominates_doubling hG e
        have h2 := prime_power_window_bounds_1 hG (G e)
        simp only [Fintype.card_sum] at hcard
        omega
      · rintro ((k | k) | (i | l))
        · exact alg_111 hL (alg_108 _ (hcs k))
        · exact alg_111 hL (h_loc_573 k)
        · exact alg_111 hL (alg_108 _ (hTs i))
        · exact alg_111 (hG.1 (hG.1 he)) (h_loc_640 l)
    obtain ⟨a, b, -, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := har_101 E₁ (G (G e)) _ ω f₁ extended_function_family
      (alg_111 ((prime_power_window_bounds_1 hG e).trans (prime_power_window_bounds_1 hG _)) hf₁) (by rw [h_loc_7514]; exact IntermediateField.mem_top)
    obtain ⟨H, hH, h_loc_24104, hspec⟩ := h_loc_23042 E₁ (G (G (G e))) _ ω IsTerm b h_loc_22282
      (fun i => alg_111 (prime_power_window_bounds_1 hG _) (extended_function_family.2.2 i)) hb analytic_polynomial_condition_of_special_linear
    have commuting_matrix_polynomial_relation : Specialises_1 ω fun i => z.val (ω i) := fun Q hQ => by
      rw [← (specialize_mv_polynomial z ω h_mem_1961 Q).2, hQ, place_val_zero]
    by_cases hbz : z.val (aeval ω b) = 0
    · exfalso
      apply eva_108
      have h1 := hspec F (fun i => z.val (ω i)) commuting_matrix_polynomial_relation (by rw [← (specialize_mv_polynomial z ω h_mem_1961 b).2]; exact hbz)
      have h2 : (fun i => z.val (ω i)) ∘ IsTerm = fun i => Rat.castHom F (X.z.val (X.y i)) := by
        funext i
        rcases i with k | i
        · exact (h_mem_757 _ (h_loc_24499 _)).2
        · exact (h_mem_757 _ (h_mem_380 i)).2
      rw [h2, aeval_map_int] at h1
      refine exceptional_mono_1 ?_ ⟨H, hH, h_loc_24104, (map_eq_zero_iff _ (Rat.castHom F).injective).1 h1⟩
      exact (iterate_le_iterate_of_le_2 hG (i := 4) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 e)
    · have hinv := hloc _ (specialize_mv_polynomial z ω h_mem_1961 b).1 hbz
      have hf : f₁ = (aeval ω b)⁻¹ * aeval ω a := by
        rw [← hab, ← mul_assoc, inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear, one_mul]
      rw [hf]
      exact mul_mem hinv (specialize_mv_polynomial z ω h_mem_1961 a).1
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, 𝒯, x', z, ⟨rfl, rfl⟩, ring_hom_ext_of_surjective_mod, fun l => ⟨?_, (hx' l).2⟩,
    h_mem_757, hgen⟩
  exact alg_111 ((iterate_le_iterate_of_le_2 hG (i := 2) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 g))
    (h_loc_640 l)

end w_arith.V.EffectiveHeightBounds.Moc_101
