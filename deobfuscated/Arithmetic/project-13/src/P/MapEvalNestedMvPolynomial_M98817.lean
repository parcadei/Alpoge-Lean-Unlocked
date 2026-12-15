import P.AnalyticLocalSection_M53365
import P.FinitePlaceEvalBound_M75967

section

noncomputable section
namespace w_arith.One
open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.SeparatingFormFamily
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.V.local_taylor_congruence (DifferentialGenericPoint)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (witt_vector_mv_polynomial_eval)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section ValuationRingParametrization
variable {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem map_eval_nested_mv_polynomial (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : f (eval_nested_mv_polynomial c x P) =
    eval_nested_mv_polynomial (f ∘ c) (f ∘ x) P :=
  RingHom.congr_fun (comp_eval_nested f c x) P

theorem eval_matrix_subst (c : γ → S) (x : ι → S') (P : MvPolynomial (γ ⊕ ι) ℤ) : eval₂ f x (subst c P) =
    eval_nested_mv_polynomial (f ∘ c) x P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eq_intCast C a, subst, map_intCast, map_intCast, ← coe_eval₂Hom, map_intCast]
  | add P Q hP hQ => simp only [subst, map_add, eval₂_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, eval₂_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [eval_nested_mv_polynomial]

theorem map_subst_1 (c : γ → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : (subst c P).map f =
    subst (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp

theorem pderiv_aeval_sum_inr (c : γ → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) : pderiv l (subst c P) =
    subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem jacobian_determinant_evaluation {σ ν : Type} [Fintype ν] [DecidableEq ν] (c : γ → S) (x : σ ⊕ ν → S')
    (ρ : ν → MvPolynomial (γ ⊕ σ ⊕ ν) ℤ) : eval₂ f x (complement_jacobian fun i => subst c (ρ i)) =
      (Matrix.of fun i j => eval_nested_mv_polynomial (f ∘ c) x (pderiv (.inr (.inr j)) (ρ i))).det := by
  rw [complement_jacobian, ← coe_eval₂Hom, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
      (congrArg (eval₂ f x) (pderiv_aeval_sum_inr c _ _)).trans (eval_matrix_subst f c x _))

theorem polynomial_relation_map {Φ : Type} {s : ℕ} {𝓜 : ProjectiveImageCriterion γ s Φ Unit} {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S}
    (h : DifferentialGenericPoint 𝓜 c T Θ v) : DifferentialGenericPoint 𝓜 (f ∘ c) (f ∘ T) (f Θ) (f ∘ v) := by
  have root : ∀ a, f (eval_polynomial_mv_polynomial c T Θ a) = eval_polynomial_mv_polynomial (f ∘ c) (f ∘ T) (f Θ) a := fun a => by
    rw [eval_polynomial_mv_polynomial, Polynomial.hom_eval₂, comp_eval_nested]
    rfl
  exact ⟨map_eval_nested_mv_polynomial f c T _ ▸ h.1.map f, by rw [← root, h.2.1, map_zero],
    fun g => by rw [← root, ← h.2.2, map_mul, map_eval_nested_mv_polynomial]; rfl⟩

theorem witt_condition_base_change {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : graded_configuration_bound I c) :
    graded_configuration_bound I (f ∘ c) := fun g hg => by
  have := congrArg f.toIntAlgHom (h g hg)
  rwa [map_zero, comp_aeval_apply] at this

theorem eval_nested_rename_inl {σ ν : Type} (c : γ → S) (x : σ ⊕ ν → S) (R : MvPolynomial (γ ⊕ σ) ℤ) :
    eval_nested_mv_polynomial c x (rename (Sum.map id .inl) R) = eval_nested_mv_polynomial c (x ∘ .inl) R := by
  rw [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename]
  exact congrArg (eval₂ _ · R) (funext fun v => by rcases v with v | v <;> rfl)

theorem nested_derivative_sum_eq {σ ν : Type} [Fintype σ] [Fintype ν] (c : γ → S) (x w : σ ⊕ ν → S)
    (R : MvPolynomial (γ ⊕ σ) ℤ) :
    ∑ l, eval_nested_mv_polynomial c x (pderiv (.inr l) (rename (Sum.map id .inl) R)) * w l =
      ∑ l, eval_nested_mv_polynomial c (x ∘ .inl) (pderiv (.inr l) R) * w (.inl l) := by
  classical
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (f := fun l : ν => _) fun l _ => ?_, add_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← eval_nested_rename_inl, ← pderiv_rename (Sum.map_injective.2
        ⟨Function.injective_id, Sum.inl_injective⟩)]
    rfl
  · rw [pderiv_eq_zero_of_notMem_vars fun h => ?_, map_zero, zero_mul]
    obtain ⟨_ | _, -, e⟩ := mem_vars_rename _ _ h <;> cases e

theorem is_etale_polynomial_presentation.spec {Φ : Type} {v : Φ → S} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : S × S × ℤ × ℤ}
    (h : is_etale_polynomial_presentation v b μ y) (u : Bool × Bool → Sˣ) :
    y.2.1 * μ.elim 0 (eval_laurent_term_1 v u) = y.1 *
        (u (false, b) ^ y.2.2.1 * u (true, b) ^ y.2.2.2 : Sˣ) := by
  have one : ∀ i (a : ℤ), ∏ j, u j ^ (Pi.single i a : Bool × Bool → ℤ) j = u i ^ a := fun i a => by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
        Pi.single_eq_same]
  rcases μ with _ | μ
  · rw [show y.1 = 0 from h, zero_mul]
    exact mul_zero _
  · simp only [Option.elim, eval_laurent_term_1, h.2, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, one,
        ← mul_assoc, h.1]

theorem map_optional_unit_monomial {Φ η : Type} [Fintype η] (v : Φ → S) (u : η → Sˣ) (μ : Option (Φ × (η → ℤ))) :
    f (μ.elim 0 (eval_laurent_term_1 v u)) = μ.elim 0
        (eval_laurent_term_1 (f ∘ v) fun j => Units.map (f : S →* S') (u j)) := by
  rcases μ with _ | μ
  · exact map_zero f
  · simp only [Option.elim, eval_laurent_term_1, map_mul, ← map_zpow, ← map_prod, Units.coe_map,
        MonoidHom.coe_coe, Function.comp]

theorem telescope : ∀ {r : ℕ} (P : Fin (r + 1) → S) (π : Fin r → S),
    (∀ j, P j.castSucc * π j = P j.succ) →
    P 0 * ∏ j, π j = P (Fin.last r)
  | 0, P, _, _ => by simp
  | r + 1, P, π, h => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc, show P 0 = (P ∘ Fin.castSucc) 0 from rfl,
      telescope (P ∘ Fin.castSucc) (fun j => π j.castSucc) fun j => h j.castSucc]
    exact h (Fin.last r)
end ValuationRingParametrization

theorem exists_weight_filtration_lift (hS : polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K] [CharP K p]
    {n : ℕ} {k : ℝ} (a : ζ → ℤ)
    {R : Pol_101 K fun _ : ζ => n} (hR : R ∈ weight_filtration_1 p _ K 1 k) : ∃ R' ∈ weight_filtration_1 p (fun _ : ζ => n) K 1 k,
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : WittCoordinateLift p ζ S), ev K _ z R' =
          ev K _ (fun i => (a i : WittVector p S) * z i) R := by
  obtain ⟨-, -, -, gen, int, -, mul, sub⟩ := hS p K n ζ _ (exists_universal_support_polynomial p (fun _ : ζ => n) K)
  obtain ⟨R', h₁, h₂⟩ := sub ζ (fun i => (a i : WittVector p _) * exists_universal_support_polynomial p (fun _ : ζ => n) K i) 1 k
    (fun i => mul 0 1 _ _ (by simpa using int (a i)) (by simpa using gen i)) ⟨R, hR, rfl⟩
  refine ⟨R', by simpa using h₁, fun S _ _ z => ?_⟩
  rw [show R' = ev K _ (fun i => (a i : WittVector p _) * exists_universal_support_polynomial p (fun _ : ζ => n) K i) R from
      (eval_elimination_coordinate R').symm.trans h₂, map_coordinate_eval]
  refine congrArg (aeval · R) (funext fun v => ?_)
  have e : WittVector.truncate n (WittVector.map
      (ev K (fun _ : ζ => n) z : (Pol_101 K fun _ : ζ => n) →+* S)
      (exists_universal_support_polynomial p (fun _ : ζ => n) K v.1.1)) =
      WittVector.truncate n (z v.1.1) := TruncatedWittVector.ext fun j => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, exists_universal_support_polynomial,
        WittVector.coeff_mk, dif_pos j.2]
    exact aeval_X _ _
  refine (WittVector.coeff_truncate _ ⟨_, v.2⟩).symm.trans
      (Eq.trans ?_ (WittVector.coeff_truncate _ ⟨_, v.2⟩))
  rw [WittCoordinateLift.map, map_mul, map_intCast, map_mul, map_mul, e]

section indexed_field_extension_principle
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}

theorem tangent_eq_zero_of_etale {γ : Type} {c : γ → L} {x w : σ ⊕ Fin r → L}
    {ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ}
    (blo_104 : IsUnit (eval x (complement_jacobian fun i => subst c (ρ i)))) (h₀ : ∀ i, w (.inl i) = 0)
    (h : ∀ i, ∑ l, eval_nested_mv_polynomial c x (pderiv (.inr l) (ρ i)) * w l = 0) : w = 0 := by
  have := Matrix.eq_zero_of_mulVec_eq_zero
      ((jacobian_determinant_evaluation (RingHom.id L) c x ρ).symm.trans_ne blo_104.ne_zero)
    (v := fun j => w (.inr j))
    (funext fun i => by simpa [Fintype.sum_sum_type, h₀, Matrix.mulVec, dotProduct] using h i)
  exact funext fun l => l.rec h₀ (congrFun this)

theorem linear_combination_of_unit_det {A : σ → Fin s' → L} {ν : σ → Fin r' → L} {span : σ → Fin s' ⊕ Fin r'}
    (h : IsUnit (Matrix.of fun i j => Sum.elim (A i) (ν i) (span j)).det) (y : σ → L) :
    ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ i, y i = ∑ k, A i k * b k + ∑ a, ν i a * b' a := by
  classical
  obtain ⟨d, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h) y
  refine ⟨fun k => ∑ j with span j = .inl k, d j, fun a => ∑ j with span j = .inr a, d j,
      fun i => ?_⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_fiberwise _ span, Fintype.sum_sum_type]
  simp only [Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j hj => ?_ <;>
    rw [Matrix.of_apply, (Finset.mem_filter.1 hj).2] <;> rfl

theorem local_ramification_identity (κ : AnalyticLocalSection σ s s' r) (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' L) {W : ℕ}
    (hκ : κ.Regular_1 z W) (u lam : Lˣ)
    (E : PolynomialVariable (σ ⊕ Fin r) r' r → L) {e₀ : L} (he : e₀ = if κ.kind = 1 then (κ.e κ.i₀ : L) else 1)
    (he₀ : e₀ ≠ 0)
    (hE : ∀ i, (κ.eval2_pderiv_sum_smul_map z i).2.1 * E i =
        (κ.eval2_pderiv_sum_smul_map z i).1 * (u ^ (κ.eval2_pderiv_sum_smul_map z i).2.2.1 * lam ^ (κ.eval2_pderiv_sum_smul_map z i).2.2.2 : Lˣ))
    (hV : ∀ a, ∃ (b : Fin s' → L) (b' : Fin r' → L), ∀ l, z.V l a = ∑ k, z.A l k * b k + ∑ a,
        z.ν l a * b' a) :
    InvariantSpanningFamily z.A z.ν (fun l a => (E (.inl (.inr (some l, a))) + κ.e l * E
        (.inl (.inr (none, a))) / u) / e₀)
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o) := by
  have u0 := u.ne_zero
  refine ⟨fun a => ?_, fun j => ?_⟩
  · let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L :=
        Matrix.of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
    have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc =
        κ.exists_valuation_adapted_coordinates z :=
      congrArg Matrix.det (Matrix.ext fun i k : Fin s' => by
        change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
        simp [M])
    obtain ⟨c, c₁, c₂, c₃⟩ := exists_normalized_kernel_vector M _ _ (base ▸ hκ.2.1.ne_zero)
    refine ⟨fun k => lam * c k.castSucc, fun l => ?_⟩
    have h₁ := hE (.inl (.inr (some l, .inl a)))
    have h₂ := hE (.inl (.inr (none, .inl a)))
    have h₃ := hE (.inr none)
    have h₄ := scaled_minor_formula M _ _ c₁ c₂ c₃ l
    rw [row_100, Fin.update_snoc_last, base, Fin.sum_univ_castSucc, c₁] at h₄
    simp only [AnalyticLocalSection.eval2_pderiv_sum_smul_map, ← he, zpow_zero, zpow_one, one_mul, zero_mul] at h₁ h₂ h₃
    simp only [M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last] at h₄
    simp only [h₂, h₃, Option.elim, one_mul, mul_zero, zero_div, add_zero,
        mul_left_comm _ (lam : L), ← Finset.mul_sum]
    rw [div_eq_iff he₀]
    refine mul_left_cancel₀ hκ.2.1.ne_zero (h₁.trans ?_)
    erw [h₄]
    ring
  · obtain ⟨c, c₁, c₂, c₃⟩ := exists_normalized_kernel_vector (κ.filtered_piece_le_homogeneous_image z) κ.τ (j.natAdd s) (hκ.2.2 _).ne_zero
    have hm := scaled_minor_formula (κ.filtered_piece_le_homogeneous_image z) κ.τ _ c₁ c₂ c₃
    choose b b' hb using hV
    obtain ⟨C, hC⟩ : ∃ C : σ ⊕ Fin r → L, ∀ l, C l =
      ∑ k, Fin.append (z.V l) (fun j => if l = .inr j then (1 : L) else 0) k * c k :=
          ⟨_, fun _ => rfl⟩
    have hF : ∀ l, ∑ k, κ.filtered_piece_le_homogeneous_image z l k * c k = if κ.kind = 1 ∧
        l ≠ κ.i₀ then κ.e κ.i₀ * C l - κ.e l * C κ.i₀ else C l := by
      intro l
      simp only [AnalyticLocalSection.filtered_piece_le_homogeneous_image, hC]
      split_ifs
      · simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      · rfl
    refine ⟨fun k => ∑ a, b a k * c (a.castAdd r), fun k => ∑ a, b' a k * c (a.castAdd r), fun i =>
        c (i.natAdd s), c₁,
      fun i hi => c₂ _ (by simpa using hi), fun l => Eq.trans (b := C l) ?_ ?_⟩
    · have h₁ := hE (.inl (.inr (some l, .inr j)))
      have h₂ := hE (.inl (.inr (none, .inr j)))
      have h₃ := hE (.inr (some j))
      have p₀ := (hκ.2.2 (j.natAdd s).castSucc).ne_zero
      have p₁ := (hκ.2.2 (j.natAdd s).succ).ne_zero
      have inv_product_pos_and_le_inv_mul_pow : κ.split_coordinate_poly (s + j) = 0 ∨ C κ.i₀ = 0 := by
        rw [AnalyticLocalSection.split_coordinate_poly]
        split_ifs with h
        · have := c₃ _ h.2
          rw [Equiv.apply_symm_apply, hF, if_neg fun h => h.2 rfl] at this
          exact .inr this
        · exact .inl rfl
      simp only [AnalyticLocalSection.eval2_pderiv_sum_smul_map, hm, hF, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val, zpow_sub₀ u0,
          zpow_one,
        ne_eq, not_true, and_false, if_false] at h₁ h₂ h₃
      simp only [Option.elim]
      rw [mul_right_comm] at h₃
      change lead (κ.filtered_piece_le_homogeneous_image z) κ.τ _ ≠ 0 at p₀
      have a₀ := zpow_ne_zero (κ.split_coordinate_poly (s + j)) u0
      have a₁ := zpow_ne_zero (κ.split_coordinate_poly (s + j + 1)) u0
      rw [eq_div_of_mul_eq p₀ h₃, eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₁),
          eq_div_of_mul_eq p₁ ((mul_comm _ _).trans h₂)]
      by_cases hk : κ.kind = 1
      · rw [if_pos hk] at he
        subst he
        by_cases hl : l = κ.i₀ <;> rcases inv_product_pos_and_le_inv_mul_pow with h | h <;>
            simp only [hk, hl, h, true_and, if_true, if_false,
          not_false_eq_true, zpow_zero] <;> field_simp <;> ring
      · rw [if_neg hk] at he
        simp only [hk, he, false_and, if_false]
        field_simp
        ring
    · rw [hC, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hb, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm, Finset.sum_comm (γ := Fin s)]
      rcases l with l | l <;> simp
end indexed_field_extension_principle

end w_arith.One

end

end

section

noncomputable section
namespace w_arith.One
open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.SeparatingFormFamily
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.V.local_taylor_congruence (DifferentialGenericPoint)
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion MonicPlaneModel)
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (witt_vector_mv_polynomial_eval)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem unit_power_relation {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ}
    (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) :
        β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) =
      (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast,
        ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂

theorem absolute_value_extension_condition_holds_1 : absolute_value_of_elimination_and_substitution := by
  classical
  intro hS _ h_arg_8497 h_loc_7240 hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl h_loc_15316 p _ hp c hc
      Ω _ _ T Θ v exists_ad_nilpotent_eigenvector_of_row_pairings hinj
  have h_le_1771 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have filtration_degree_additivity : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have h_le_4989 : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans filtration_degree_additivity
  have IntegralPolynomials : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have h_le_590 : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W :=
      (Nat.mul_le_mul h_le_1771 (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (padic_matrix_set_transform p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := h_loc_15316 _ _ T Θ v (witt_condition_base_change φ hc) exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨⟨b₁, -, b₃, b₄, h_loc_19190, b₆⟩, ⟨-, -, h_le_8812, -, b₈, h_le_5873⟩, -⟩ :=
    h_loc_15316 _ _ _ _ _ (witt_condition_base_change cc (witt_condition_base_change φ hc)) (polynomial_relation_map cc exists_ad_nilpotent_eigenvector_of_row_pairings)
  simp only [IndexedCoordinateData.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ h_loc_19190 b₆ h_le_8812 b₈ h_le_5873
  set x : WittCoordinateLift p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have theta_valuation_criterion : ∀ P, witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) x (subst (c ∘ j) P) = eval_nested_mv_polynomial (φ ∘ c ∘ j) x P := eval_matrix_subst φ _ x
  obtain ⟨Q, hQ⟩ := h_arg_8497 p (padic_matrix_set_transform p) σ (Fin r) (fun i => subst (c ∘ j) (𝓛.ρ i)) K δ l y
      (by simpa using hr) h_le_1771
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← map_subst_1, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (padic_matrix_set_transform p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
      Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have h_loc_24002 := h_loc_7240 p (2 ^ l) (padic_matrix_set_transform p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => subst (c ∘ j) (P i)) x (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [theta_valuation_criterion] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(eval_nested_rename_inl _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval (fun l => (x l).coeff 0) (subst (WittVector.constantCoeff ∘ c ∘ j) P) =
          eval_nested_mv_polynomial ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := eval_matrix_subst _ _ _
      simp only [polynomial_coordinate_family_condition, map_subst_1, pderiv_aeval_sum_inr, e]
      refine ⟨?_, fun w h₀ h => tangent_eq_zero_of_etale b₄
          (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero
        (v := fun i => w (.inl i)) (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(eval_nested_rename_inl _ _ _).trans (h_loc_19190 i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i)
              (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hi]
          exact (nested_derivative_sum_eq _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i,
          .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (RelationTerm fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) =>
          2 ^ l + 1) →
        RelationTerm fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _))))
            (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [pderiv_aeval_sum_inr, theta_valuation_criterion]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (map_eval_nested_mv_polynomial cc _ _ _)).trans
          ((nested_derivative_sum_eq _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (map_eval_nested_mv_polynomial cc _ _ _)).trans
            (h_le_8812 k i))
  obtain ⟨Q', h_arg_12905, h_arg_11111, hR⟩ := hT p (2 ^ l) (padic_matrix_set_transform p) Ω σ _ r' r D W l' _ Q x
      (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (theta_valuation_criterion _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans
          ((jacobian_determinant_evaluation _ _ _ _).trans (jacobian_determinant_evaluation (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) h_loc_24002
    (fun i a => by
      simp only [pderiv_aeval_sum_inr, theta_valuation_criterion, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (linear_combination_of_unit_det h_le_5873)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (padic_matrix_set_transform p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, bounded_adjoin_representation p (padic_matrix_set_transform p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) := fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, h_arg_14753, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', h_arg_12905, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h_arg_14753 a ha).trans ?_, e₁ ▸ h_arg_11111, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.exists_chart_for_parameter_fiber f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, h_arg_5943, complex_function_pairing⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.coordinate_pow_mem_of_homogeneous_system D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [AnalyticLocalSection.coordinate_pow_mem_of_homogeneous_system, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [if_pos h] at e0⟩, rfl, rfl⟩),
        .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', h_arg_10953, hR'⟩ := exists_weight_filtration_lift hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) h_arg_5943
  refine ⟨R', mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h_arg_10953 a ha).trans (Nat.cast_le.2 ?_),
      fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W h_le_1771)
    linarith
  clear h_loc_24002 hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ h_loc_19190 b₆ h_le_8812 b₈ h_le_5873 mem theta_valuation_criterion hinj hy hl
      h_arg_8497 h_loc_7240 hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := witt_condition_base_change χ (witt_condition_base_change φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := h_loc_15316 _ _ _ _ _ sat (polynomial_relation_map χ exists_ad_nilpotent_eigenvector_of_row_pairings)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, h_le_4040, h_loc_18788, -, h_loc_3906⟩, h_loc_20224⟩ :=
    h_loc_15316 _ _ _ _ _ (witt_condition_base_change cc' sat) (polynomial_relation_map cc' (polynomial_relation_map χ exists_ad_nilpotent_eigenvector_of_row_pairings))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨h_arg_2123, -, h_loc_16118⟩ := h_loc_20224 f
  rw [hκ] at reg hβ hE h_arg_2123 h_loc_16118
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := local_ramification_identity κ _ h_arg_2123 _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω'))
      (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (h_loc_16118 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ h_le_4040 h_loc_18788 h_loc_3906
      obtain ⟨b, b', h⟩ := linear_combination_of_unit_det h_loc_3906 fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (tangent_eq_zero_of_etale d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← mul_assoc _ _ (b _),
        ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, h_le_4040 _ i, h_loc_18788 _ i, zero_mul, Finset.sum_const_zero,
          add_zero, sub_zero]
  simp only [← map_optional_unit_monomial cc', IndexedCoordinateData.map, ← name cc', ← name χ] at ad
  have hx : WittCoordinateLift.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x :=
      funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, hle_121⟩ : ∃ E, E = 𝒩.classes.eval2_pderiv_sum_smul_map (χ ∘ v) u f := ⟨_, rfl⟩
  have h_loc_129 : ∀ i, (𝒩.classes.z f i).elim 0 (eval_laurent_term_1 (χ ∘ v) u) = E i := fun i => by rw [hle_121]; rfl
  simp only [h_loc_129] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by
    simpa [AnalyticLocalSection.eval2_pderiv_sum_smul_map] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [AnalyticLocalSection.eval2_pderiv_sum_smul_map] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [AnalyticLocalSection.eval2_pderiv_sum_smul_map, AnalyticLocalSection.local_exponent_sum_sub_correction, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ h_le_4040 h_loc_18788 h_loc_3906 h_loc_20224 c₂ h_arg_2123 h_loc_16118 h_loc_15316 hS name h_loc_129 sat h_arg_12905 h_arg_14753 h_arg_5943 h_arg_10953 two filtration_degree_additivity K1 D2
      h_le_4989 IntegralPolynomials h_le_590 h_le_1771 hK hr
  clear h_arg_11111 e0 L₁ L₂ L₃ exists_ad_nilpotent_eigenvector_of_row_pairings hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' :=
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have exists_derivative_valuation_step : ∀ j : Fin r, κ.subset_coordinate_polynomial z (j.natAdd s).castSucc * (U ^ κ.split_coordinate_poly (s + j) : _ˣ) * π
      (some j) =
      κ.subset_coordinate_polynomial z (j.natAdd s).succ * (U ^ κ.split_coordinate_poly (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.split_coordinate_poly (s + j + 1)) (κ.split_coordinate_poly (s + j)), zpow_add, Units.val_mul,
        ← mul_assoc (κ.subset_coordinate_polynomial z (j.natAdd s).succ),
      ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁, padic_coordinate_eval, hR', complex_function_pairing Ω' (fun l => E (.inl (.inl (.inl (some l)))))
      (fun l => E (.inl (.inl (.inr l)))) U
    (𝒩.classes.local_exponent_sum_sub_correction (χ ∘ v) u f) (fun q => E (.inl (.inr q))) π
        (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, hle_121, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.split_coordinate_poly (s + j + 1)).isUnit
      rw [← exists_derivative_valuation_step] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [AnalyticLocalSection.eval2_pderiv_sum_smul_map] using hE (.inl (.inr (none, .inl a)))
    · simpa [AnalyticLocalSection.eval2_pderiv_sum_smul_map, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (InvariantSpanningFamily _ _ _) (funext fun o =>
        (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) =>
        κ.subset_coordinate_polynomial z ⟨s + j, by omega⟩ * (U ^ κ.split_coordinate_poly (s + j) : _ˣ)) _ exists_derivative_valuation_step
    change κ.subset_coordinate_polynomial z ⟨s, _⟩ * (U ^ κ.split_coordinate_poly s : _ˣ) * _ =
        κ.subset_coordinate_polynomial z (Fin.last _) * (U ^ κ.split_coordinate_poly (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact unit_power_relation (reg.2.2 _) this hβ

end w_arith.One

end

end
