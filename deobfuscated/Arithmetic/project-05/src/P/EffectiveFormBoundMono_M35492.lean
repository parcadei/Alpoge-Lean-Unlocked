module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial Module
open Fintype (card)

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private lemma prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hG) hij b).trans (hG.1.iterate j hb)

private lemma succ_mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : (b + 1) * (b + 2) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc (b + 1) * (b + 2) ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma bounded_filtration_estimate {G : ℕ → ℕ} (hG : Num_100 G) {a b d M : ℕ} (ha : a ≤ b * M) (hb : b ≤ M)
    (hd : d ≤ M) : a + b + b + d + 2 ≤ G M := by
  have := succ_mul_le_prime_power_window hG M
  have : b * M ≤ M * M := Nat.mul_le_mul_right _ hb
  nlinarith

private lemma derivation_jacobian_eq {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    der_108 d u = FieldExtensionData.der_117 d u :=
  (Matrix.det_transpose _).symm

private lemma algebraic_independence_exchange {K ι ι' : Type} [Field K] [CharZero K] {x : ι → K}
    {t : ι' → K} (h : IsTranscendenceBasis ℚ (Sum.elim x t)) : IsTranscendenceBasis (gen x) t := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hswap : Sum.elim x t ∘ Sum.swap = Sum.elim t x := by ext (_ | _) <;> rfl
  have hind : AlgebraicIndependent ℚ (Sum.elim t x) :=
    hswap ▸ h.1.comp _ Sum.swap_leftInverse.injective
  refine (AlgebraicIndependent.sumElim_iff.mp hind).2.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have := h.isAlgebraic
  rw [show Algebra.adjoin ℚ (Set.range (Sum.elim x t)) =
    (Algebra.adjoin (Algebra.adjoin ℚ (Set.range x)) (Set.range t)).restrictScalars ℚ by
      rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin]] at this
  exact this

private lemma fg_top_of_generating_family {K ι : Type} [Field K] [CharZero K] [Finite ι]
    (L : IntermediateField ℚ K) (v : ι → K) (wed_100 : gen v = ⊤) :
    (⊤ : IntermediateField L K).FG := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x ∈ gen v := wed_100 ▸ IntermediateField.mem_top
  have hle : gen v ≤
      (IntermediateField.adjoin L (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      IntermediateField.subset_adjoin L _ (by simp [← hi])
  exact hle hx

private lemma transcendence_basis_derivation_estimate_1 (ext : FieldExtensionData.absolute_value_valuation_condition_1) (X : FieldWithFinitelyGeneratedSubfield)
    (E : Derivation ℚ X.K X.K) (hE : FieldExtensionData.derivation_relation X.κ E) :
    E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section Point
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

private lemma val_eq_hom_of_mem {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma residue_congr_mul {x x' : K} (hx : x ∈ z.A) (hx' : x' ∈ z.A) :
    z.val (x * x') = z.val x * z.val x' := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hx', val_eq_hom_of_mem z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

private lemma val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]
  exact map_one z.φ

private lemma place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private lemma val_inv_mul_val {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ * z.val x = 1 := by
  rw [← residue_congr_mul z hx' hx, inv_mul_cancel₀ h0, val_100]

private lemma exists_maximal_valuation_coordinate {β : Type} [Finite β] (v : AbsoluteValue F ℝ) (M : β → K)
    (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0) :
    ∃ b₀, M b₀ ≠ 0 ∧ z.val (M b₀) ≠ 0 ∧ ∀ b, v (z.val (M b / M b₀)) ≤ 1 := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => M b ≠ 0)
    (fun b => v (z.val (M b))) ⟨b₁, by simpa using h₁⟩
  have h₀ : M b₀ ≠ 0 := (Finset.mem_filter.mp hb₀).2
  have hinv := val_inv_mul_val z (hM b₀).1 (hM b₀).2 h₀
  have wed_100 : z.val (M b₀) ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  refine ⟨b₀, h₀, wed_100, fun b => ?_⟩
  by_cases hb : M b = 0
  · simp [hb, place_val_zero]
  rw [div_eq_mul_inv, residue_congr_mul z (hM b).1 (hM b₀).2, map_mul]
  have hle : v (z.val (M b)) ≤ v (z.val (M b₀)) := hmax b (by simpa using hb)
  have bounded_field_representation_one : v (z.val (M b₀)⁻¹) * v (z.val (M b₀)) = 1 := by rw [← map_mul, hinv, map_one]
  nlinarith [v.nonneg (z.val (M b₀)⁻¹)]

end Point

private lemma invariant_siegel_family_integrality {G : ℕ → ℕ} (hR : absolute_height_condition_37 G) (E : FinitelyIndexedField) (g : ℕ)
    {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (ρ : E.K) (P : Prop)
    (hc : E.Inv_100 g c) (hy : E.Inv_100 g y) (hρ : Alg_102 g E.y ρ)
    (h : P → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ) :
    ∃ S : Finset E.K, subgroup_growth_condition (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F]
      (z : FieldValuedPoint E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
      (∀ i, w (z.val (y i)) ≤ 1) → P →
        w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  by_cases hP : P
  · obtain ⟨S, hS, hSc, hb⟩ := hR E g γ ι c y ρ hc hy hρ (h hP)
    exact ⟨S, hS, hSc, fun F _ z hS hy hρ w μ hμ hw hy' _ => hb F z hS hy hρ w μ hμ hw hy'⟩
  · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun _ _ _ _ _ _ _ _ _ _ _ hp => absurd hp hP⟩

private lemma prime_matrix_derivation_condition {K F β : Type} [Field K] [Field F] [Finite β] (z : FieldValuedPoint K F)
    (v : AbsoluteValue F ℝ) (N r : ℝ) (f : K) (M : β → K) (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A)
    (hf : f ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0)
    (scaled_root_bound : ∀ b₀, M b₀ ≠ 0 → (∀ b, v (z.val (M b / M b₀)) ≤ 1) →
      v (z.val (f / M b₀)) ≤ N * r ∧ (IsNonarchimedean v → v (z.val (f / M b₀)) ≤ r)) :
    ∃ b₀, z.val (M b₀) ≠ 0 ∧ v (z.val f) ≤ N * r * v (z.val (M b₀)) ∧
      (IsNonarchimedean v → v (z.val f) ≤ r * v (z.val (M b₀))) := by
  obtain ⟨b₀, h0, height_cons_one_le_sum, hle⟩ := exists_maximal_valuation_coordinate z v M hM h₁
  obtain ⟨hb, hb'⟩ := scaled_root_bound b₀ h0 hle
  have hq : f / M b₀ ∈ z.A := by rw [div_eq_mul_inv]; exact z.A.mul_mem hf (hM b₀).2
  have com_102 : v (z.val f) = v (z.val (f / M b₀)) * v (z.val (M b₀)) := by
    rw [← map_mul, ← residue_congr_mul z hq (hM b₀).1, div_mul_cancel₀ _ h0]
  refine ⟨b₀, height_cons_one_le_sum, ?_, fun hna => ?_⟩
  · rw [com_102]; exact mul_le_mul_of_nonneg_right hb (v.nonneg _)
  · rw [com_102]; exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

private lemma sized_family_estimate {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (h_loc_4808 : number_field_bound_condition_5 G)
    {g : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (hX : Sized_1 g X y c w) {m : ℕ} (j : Fin m → γ)
    (hbasis : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) {x₀ : X.K} (hx₀ : Alg_102 g y x₀)
    (d : Derivation ℚ X.K X.K) (hc : ∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1)
    (h_loc_10579 : ∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) {x : X.K} (hx : Alg_102 g y x) :
    Alg_102 (G^[4] (2 * g)) y (d x / x) := by
  classical
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hg : ∀ i, g ≤ G^[i] (2 * g) := fun i =>
    (by omega : g ≤ 2 * g).trans (maj_100 hG (Nat.zero_le i) le_rfl)
  have hei_103 : ∀ v : X.K, v = 0 ∨ v = 1 → Alg_102 (G (2 * g)) y v := by
    have h₀ : Alg_102 (2 * g) y x₀ := alg_111 (hg 0) hx₀
    have hq := (hS.1 E (2 * g) _ _ h₀ h₀).2.2.2.2.2
    rintro v (rfl | rfl)
    · simpa using hq 0 (by simp)
    · simpa using hq 1 (by simpa using Nat.one_le_two_pow)
  have h_inj_42 : Function.Injective j := fun a b h =>
    Sum.inl_injective (hbasis.1.injective (by simp [h]))
  have hm : m ≤ card γ := by simpa using Fintype.card_le_of_injective j h_inj_42
  have hsub : gen (c ∘ j) ≤ X.κ := hX.base ▸
    IntermediateField.adjoin.mono ℚ _ _ (Set.range_comp_subset_range j c)
  let X' : FieldWithFinitelyGeneratedSubfield :=
    { K := X.K, κ := gen (c ∘ j), local_field_condition_5 := ⟨Finset.univ.image (c ∘ j), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := fg_top_of_generating_family _ _ hX.top, s := X.s, T := X.T,
      basis := algebraic_independence_exchange hbasis, D := X.D,
      vertical := fun i x hx => X.vertical i x (hsub hx), dual := X.dual }
  have h_loc_6257 := hX.card_le
  have height_linear_forms_le : ∀ {x : X.K}, Alg_102 g y x → Alg_102 (G (2 * g)) y x := fun h =>
    alg_111 (hg 1) h
  have hX' : Sized_1 (G (2 * g)) X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hX.indep, base := rfl
      top := by
        rw [eq_top_iff, ← hX.top]
        exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have : 2 * g ≤ G^[1] (2 * g) := prime_power_window_bounds_1 hG _
        simp only [Fintype.card_sum, Fintype.card_fin]
        change card τ + m + (card γ + card μ) + X.s ≤ G^[1] (2 * g)
        omega
      size := ⟨fun b => height_linear_forms_le (hX.size.1 (j b)), fun l => by
        cases l with
        | inl b => exact height_linear_forms_le (hX.size.1 b)
        | inr b => exact height_linear_forms_le (hX.size.2.1 b), fun i => height_linear_forms_le (hX.size.2.2 i)⟩ }
  have hd : Alg_102 (G^[2] (2 * g)) y (d x) :=
    h_loc_4808 (G (2 * g)) X' τ (Fin m) (γ ⊕ μ) y (c ∘ j) (Sum.elim c w) d hX'
      (fun b => hei_103 _ (hc b)) (fun i => hei_103 _ (h_loc_10579 i)) x (height_linear_forms_le hx)
  have hi : Alg_102 (G^[3] (2 * g)) y x⁻¹ :=
    (hS.1 E (G^[2] (2 * g)) x x (alg_111 (hg 2) hx) (alg_111 (hg 2) hx)).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 E (G^[3] (2 * g)) _ _ (alg_111 (maj_100 hG (by norm_num) le_rfl)
    hd) hi).2.1

theorem absolute_value_bound_holds_1 : jacobian_comparison_of_lift := by
  classical
  intro h_arg_3057 h_arg_2128 h_arg_13044 h_arg_3723 G G' hL hS h_loc_4808 hR g X τ γ μ _ _ _ y c w hX K₀ _ _ h_loc_20226 ι n aev_100
    T₀ hT B _ u hcard hu blo_104
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · exact ⟨1, ∅, ∅, ⟨by simp, by simp⟩, by simp, subset_rfl, fun F _ z _ =>
      ⟨by rw [val_100]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := h_arg_3057 X γ c hX.base K₀ h_loc_20226 ι n aev_100 T₀ hT
  have hG := hL.1
  set norm_kronecker_eq_mul : ℕ → ℕ := fun i => G^[i] (2 * g)
  have kronecker_bound_add_single : ∀ i, G (norm_kronecker_eq_mul i) = norm_kronecker_eq_mul (i + 1) := fun i =>
    (Function.iterate_succ_apply' G i _).symm
  have supported_mono_of_le : ∀ {i i'}, i ≤ i' → norm_kronecker_eq_mul i ≤ norm_kronecker_eq_mul i' := fun h => maj_100 hG h le_rfl
  have two_le : 2 * g ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have zero_backward_orbit : norm_kronecker_eq_mul 0 = 2 * g := rfl
  have pow_le : (g + 2) ^ (g + 2) ≤ norm_kronecker_eq_mul 1 :=
    (hG.2 g).trans ((hG.1 (by omega : g ≤ 2 * g)).trans_eq (Function.iterate_one G ▸ rfl))
  have generated_le_of_subset : ∀ i ≤ 98, norm_kronecker_eq_mul i ≤ G' g := fun i hi =>
    calc norm_kronecker_eq_mul i = G^[i] (2 * g) := rfl
      _ ≤ G^[i] (G g) := hG.1.iterate i two_le
      _ = G^[i + 1] g := (Function.iterate_succ_apply G i g).symm
      _ ≤ G^[99] g := maj_100 hG (by omega) le_rfl
      _ ≤ G' g := hL.2 g
  have h_loc_6257 := hX.card_le
  have hs : X.s ≤ g := by omega
  have hng : n ≤ g := by omega
  have hgl : ∀ i, g ≤ norm_kronecker_eq_mul i := fun i => (show g ≤ norm_kronecker_eq_mul 0 by omega).trans (supported_mono_of_le (Nat.zero_le i))
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have height_linear_forms_le : ∀ {i i' : ℕ} {x : X.K}, i ≤ i' → Alg_102 (norm_kronecker_eq_mul i) y x → Alg_102 (norm_kronecker_eq_mul i') y x :=
    fun h => alg_111 (supported_mono_of_le h)
  have hg : ∀ i {x : X.K}, Alg_102 g y x → Alg_102 (norm_kronecker_eq_mul i) y x := fun i =>
    alg_111 (hgl i)
  have hmul : ∀ i {x x' : X.K}, Alg_102 (norm_kronecker_eq_mul i) y x → Alg_102 (norm_kronecker_eq_mul i) y x' →
      Alg_102 (norm_kronecker_eq_mul (i + 1)) y (x * x') := fun i {x x'} hx hx' => by
    rw [← kronecker_bound_add_single]; exact (hS.1 E (norm_kronecker_eq_mul i) x x' hx hx').2.1
  have hinv : ∀ i {x : X.K}, Alg_102 (norm_kronecker_eq_mul i) y x → Alg_102 (norm_kronecker_eq_mul (i + 1)) y x⁻¹ :=
    fun i {x} hx => by rw [← kronecker_bound_add_single]; exact (hS.1 E (norm_kronecker_eq_mul i) x x hx hx).2.2.2.1
  have dif_105 : ∀ i {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K), card ι ≤ norm_kronecker_eq_mul i →
      (∀ a b, Alg_102 (norm_kronecker_eq_mul i) y (M a b)) → Alg_102 (norm_kronecker_eq_mul (i + 1)) y M.det :=
    fun i ι _ _ M hc hM => by rw [← kronecker_bound_add_single]; exact (hS.2.1 E (norm_kronecker_eq_mul i) ι).2 M hc hM
  have hdx : ∀ d : Derivation ℚ X.K X.K, (∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1) →
      (∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) → ∀ x, Alg_102 g y x →
        Alg_102 (norm_kronecker_eq_mul 4) y (d x / x) := fun d hc h_loc_10579 x hx =>
    sized_family_estimate hG hS h_loc_4808 hX j hbasis (blo_104 a₀).2 d hc h_loc_10579 hx
  have szp_100 : ∀ l : Fin k ⊕ Fin X.s,
      (∀ b, Sum.elim δ X.D l (c (j b)) = 0 ∨ Sum.elim δ X.D l (c (j b)) = 1) ∧
      ∀ i, Sum.elim δ X.D l (X.T i) = 0 ∨ Sum.elim δ X.D l (X.T i) = 1 := by
    rintro (a | i)
    · exact ⟨(hδ a).2.2, fun i => .inl ((hδ a).2.1 i)⟩
    · refine ⟨fun b => .inl (X.vertical i _ ?_), fun i' => ?_⟩
      · exact hX.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨j b, rfl⟩
      · simp only [Sum.elim_inr, X.dual]
        split_ifs <;> simp
  let ξ : B → Fin k ⊕ Fin X.s → X.K := fun a => ι ∘ u a ∘ e
  let full : B → X.K := fun a => FieldExtensionData.der_117 (Sum.elim δ X.D) (ξ a)
  let β := Fin X.s → Fin k ⊕ Fin X.s
  let exists_nonzero_single_mem_span : B → β → X.K := fun a b => FieldExtensionData.der_117 X.D (ξ a ∘ b)
  have analytic_bound_of_normalizer_reduction : card (Fin k ⊕ Fin X.s) = n := by simpa using Fintype.card_congr e
  have h_loc_12449 : ∀ a, Alg_102 (norm_kronecker_eq_mul 5) y (full a) := fun a =>
    dif_105 4 _ (by rw [analytic_bound_of_normalizer_reduction]; exact hng.trans (hgl 4))
      fun i l => hdx _ (szp_100 l).1 (szp_100 l).2 _ (hu a (e i))
  have h_loc_23685 : ∀ a b, Alg_102 (norm_kronecker_eq_mul 5) y (exists_nonzero_single_mem_span a b) := fun a b =>
    dif_105 4 _ (by simpa using hs.trans (hgl 4))
      fun i l => hdx _ (szp_100 (.inr l)).1 (szp_100 (.inr l)).2 _ (hu a (e (b i)))
  have h_loc_11483 : ∀ a, ι (der_108 aev_100 (u a)) ≠ 0 := fun a => (map_ne_zero ι).mpr (blo_104 a).1
  have h_loc_21859 : ∀ a, full a = ψ * ι (der_108 aev_100 (u a)) := fun a => by
    rw [derivation_jacobian_eq]; exact hcon (u a)
  have hψs : Alg_102 (norm_kronecker_eq_mul 6) y ψ := by
    have : ψ = full a₀ * (ι (der_108 aev_100 (u a₀)))⁻¹ := by
      rw [h_loc_21859, mul_inv_cancel_right₀ (h_loc_11483 a₀)]
    rw [this]
    exact hmul 5 (h_loc_12449 a₀) (hinv 4 (hg 4 (blo_104 a₀).2))
  have h_inj_64 : Alg_102 (norm_kronecker_eq_mul 7) y ψ⁻¹ := hinv 6 hψs
  have hquot : ∀ {x x' : X.K}, Alg_102 (norm_kronecker_eq_mul 5) y x → Alg_102 (norm_kronecker_eq_mul 5) y x' →
      Alg_102 (norm_kronecker_eq_mul 7) y (x / x') := fun hx hx' => by
    rw [div_eq_mul_inv]; exact hmul 6 (height_linear_forms_le (by norm_num) hx) (hinv 5 hx')
  have hβ : card β = n ^ X.s := by simp only [β, Fintype.card_fun, analytic_bound_of_normalizer_reduction, Fintype.card_fin]
  have hP : card (B × β) ≤ (g + 2) ^ (g + 2) := by
    rw [Fintype.card_prod, hβ]
    calc card B * n ^ X.s ≤ (g + 2) * (g + 2) ^ X.s :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (g + 2) ^ (X.s + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_1176 : card (B × β) ≤ norm_kronecker_eq_mul 7 := hP.trans (pow_le.trans (supported_mono_of_le (by norm_num)))
  have h_le_1980 : card β ≤ norm_kronecker_eq_mul 7 := (Fintype.card_le_of_surjective Prod.snd
    fun b => ⟨(a₀, b), rfl⟩).trans h_le_1176
  have hcF : E.Inv_100 (norm_kronecker_eq_mul 7) c := ⟨(by omega : card τ ≤ g).trans (hgl 7),
    (by omega : card γ ≤ g).trans (hgl 7), fun l => hg 7 (hX.size.1 l)⟩
  choose Sf h_finite_53 h_arg_2137 h_le_6888 using fun p : B × β =>
    invariant_siegel_family_integrality hR E (norm_kronecker_eq_mul 7) c (fun b => exists_nonzero_single_mem_span p.1 b / exists_nonzero_single_mem_span p.1 p.2) (full p.1 / exists_nonzero_single_mem_span p.1 p.2)
      (exists_nonzero_single_mem_span p.1 p.2 ≠ 0) hcF ⟨(by omega : card τ ≤ g).trans (hgl 7), h_le_1980,
        fun b => hquot (h_loc_23685 p.1 b) (h_loc_23685 p.1 p.2)⟩ (hquot (h_loc_12449 p.1) (h_loc_23685 p.1 p.2))
      fun h => hX.base ▸ h_arg_2128 X.K X.κ X.fg k X.s δ X.D (fun a => (hδ a).1)
        (transcendence_basis_derivation_estimate_1 h_arg_3723 X) (ξ p.1) p.2 h
  let h_loc_20152 : Finset X.K := Finset.univ.biUnion Sf
  let i₁ : Finset X.K := Finset.univ.image fun p : B × β => exists_nonzero_single_mem_span p.1 p.2
  let i₂ : Finset X.K := Finset.univ.image fun p : B × β => (exists_nonzero_single_mem_span p.1 p.2)⁻¹
  let i₃ : Finset X.K := Finset.univ.image fun a => ι (der_108 aev_100 (u a))
  let 𝒢 : Finset X.K := h_loc_20152 ∪ i₁ ∪ i₂ ∪ i₃ ∪ {ψ, ψ⁻¹}
  have h_mem_1553 : ∀ x, x ∈ h_loc_20152 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ 𝒢 := by
    intro x hx
    simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ψ, h_loc_20152, 𝒢, ⟨?_, ?_⟩, ?_, fun x hx => h_mem_1553 x (.inl hx), ?_⟩
  · have h_mem_2148 : h_loc_20152.card ≤ card (B × β) * norm_kronecker_eq_mul 8 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p, (Sf p).card ≤ ∑ _p : B × β, norm_kronecker_eq_mul 8 :=
            Finset.sum_le_sum fun p _ => (kronecker_bound_add_single 7) ▸ (h_finite_53 p).1
        _ = card (B × β) * norm_kronecker_eq_mul 8 := by simp
    have e₁ : 𝒢.card ≤ (h_loc_20152 ∪ i₁ ∪ i₂ ∪ i₃).card + ({ψ, ψ⁻¹} : Finset X.K).card :=
      Finset.card_union_le _ _
    have e₂ := Finset.card_union_le (h_loc_20152 ∪ i₁ ∪ i₂) i₃
    have e₃ := Finset.card_union_le (h_loc_20152 ∪ i₁) i₂
    have e₄ := Finset.card_union_le h_loc_20152 i₁
    have f₁ : i₁.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₂ : i₂.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₃ : i₃.card ≤ card B := Finset.card_image_le.trans (by simp)
    have f₄ : ({ψ, ψ⁻¹} : Finset X.K).card ≤ 2 := Finset.card_le_two
    have := bounded_filtration_estimate hG h_mem_2148 (h_le_1176.trans (supported_mono_of_le (by norm_num)))
      ((by omega : card B ≤ g).trans (hgl 8))
    rw [kronecker_bound_add_single] at this
    exact (by omega : 𝒢.card ≤ norm_kronecker_eq_mul (8 + 1)).trans (generated_le_of_subset 9 (by norm_num))
  · intro x hx
    have h_loc_9582 : ∀ {x : X.K}, Alg_102 (norm_kronecker_eq_mul 8) y x → Alg_102 (G' g) y x :=
      alg_111 (generated_le_of_subset 8 (by norm_num))
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h_loc_9582 (height_linear_forms_le (by norm_num) hψs)
      · rw [Finset.mem_singleton.mp hx]; exact h_loc_9582 (height_linear_forms_le (by norm_num) h_inj_64)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_loc_9582 (hg 8 (blo_104 a).2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_loc_9582 (height_linear_forms_le (by norm_num) (hinv 5 (h_loc_23685 p.1 p.2)))
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
      exact h_loc_9582 (by rw [← kronecker_bound_add_single]; exact (h_finite_53 p).2 x hp)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_loc_9582 (height_linear_forms_le (by norm_num) (h_loc_23685 p.1 p.2))
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hX.base ▸ h_arg_2137 p x hp
  intro F _ z h𝒢
  have hA : ∀ {x}, x ∈ h_loc_20152 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ z.A :=
    fun h => h𝒢 _ (h_mem_1553 _ h)
  have h_loc_23242 : ψ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inl rfl)))))
  have h_mem_1945 : ψ⁻¹ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inr rfl)))))
  have h_le_8298 : ∀ a b, exists_nonzero_single_mem_span a b ∈ z.A ∧ (exists_nonzero_single_mem_span a b)⁻¹ ∈ z.A := fun a b =>
    ⟨hA (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))),
      hA (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))⟩
  have h_loc_14464 : ∀ a, ι (der_108 aev_100 (u a)) ∈ z.A := fun a =>
    hA (.inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  refine ⟨right_ne_zero_of_mul_eq_one (val_inv_mul_val z h_loc_23242 h_mem_1945 hψ), fun v r hr h_loc_15499 a => ?_⟩
  have eva_108 : full a ≠ 0 := by rw [h_loc_21859]; exact mul_ne_zero hψ (h_loc_11483 a)
  obtain ⟨b₁, hb₁⟩ := h_arg_13044 X.K k X.s δ X.D (ξ a) eva_108
  have hfA : full a ∈ z.A := by rw [h_loc_21859]; exact z.A.mul_mem h_loc_23242 (h_loc_14464 a)
  obtain ⟨b₀, height_cons_one_le_sum, hb, hb'⟩ := prime_matrix_derivation_condition z v (G (norm_kronecker_eq_mul 7)) r (full a) (exists_nonzero_single_mem_span a) (h_le_8298 a) hfA hb₁
    fun b₀ h0 hle => h_le_6888 (a, b₀) F z
      (fun x hx => hA (.inl (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)))
      (fun b => by rw [div_eq_mul_inv]; exact z.A.mul_mem (h_le_8298 a b).1 (h_le_8298 a b₀).2)
      (by rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (h_le_8298 a b₀).2) v r hr
      (fun x hx => h_loc_15499 x (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)) hle h0
  have com_102 : z.val ψ * z.val (ι (der_108 aev_100 (u a))) = z.val (full a) := by
    rw [← residue_congr_mul z h_loc_23242 (h_loc_14464 a), h_loc_21859]
  have hlj : der_108 X.D (ι ∘ u a ∘ (e ∘ b₀)) = exists_nonzero_single_mem_span a b₀ := derivation_jacobian_eq _ _
  have polynomial_matrix_identity : (G (norm_kronecker_eq_mul 7) : ℝ) ≤ G' g := by
    exact_mod_cast (kronecker_bound_add_single 7).trans_le (generated_le_of_subset 8 (by norm_num))
  refine ⟨e ∘ b₀, by rw [hlj]; exact height_cons_one_le_sum, ?_, fun hna => ?_⟩
  · rw [hlj, com_102]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right polynomial_matrix_identity (by linarith))
      (v.nonneg _))
  · rw [hlj, com_102]
    exact hb' hna

end w_arith.V.EffectiveForm_1.Field
