import P.ScaledMinorFormula_M94037
import P.CompEvalNested_M41422

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open MvPolynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberFieldPolynomials_7.FiltrationBreakpoints
  ParametricPolynomialData
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section ValuationRingParametrization
variable {γ ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem map_eval_nested_mv_polynomial (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : f (eval_sum_vars c x P) =
    eval_sum_vars (f ∘ c) (f ∘ x) P :=
  RingHom.congr_fun (PolynomialAlgebra_2.comp_eval_nested f c x) P

theorem eval_matrix_subst (c : γ → S) (x : ι → S') (P : MvPolynomial (γ ⊕ ι) ℤ) : eval₂ f x
    (MultivariateArithmetic.exponential_integrability_inequality.subst c P) =
    eval_sum_vars (f ∘ c) x P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eq_intCast C a, MultivariateArithmetic.exponential_integrability_inequality.subst, map_intCast, map_intCast,
             ← coe_eval₂Hom, map_intCast]
  | add P Q hP hQ => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add, eval₂_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul, eval₂_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [eval_sum_vars]

theorem map_subst_1 (c : γ → S) (P : MvPolynomial (γ ⊕ ι) ℤ) : (MultivariateArithmetic.exponential_integrability_inequality.subst c P).map
    f =
    MultivariateArithmetic.exponential_integrability_inequality.subst (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add P Q hP hQ => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp

theorem pderiv_aeval_sum_inr (c : γ → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) : pderiv l
    (MultivariateArithmetic.exponential_integrability_inequality.subst c P) =
    MultivariateArithmetic.exponential_integrability_inequality.subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add P Q hP hQ => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem jacobian_determinant_evaluation {σ ν : Type} [Fintype ν] [DecidableEq ν] (c : γ → S) (x : σ ⊕ ν → S')
    (ρ : ν → MvPolynomial (γ ⊕ σ ⊕ ν) ℤ) : eval₂ f x (complement_jacobian
        fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) =
      (Matrix.of fun i j => eval_sum_vars (f ∘ c) x (pderiv (.inr (.inr j)) (ρ i))).det := by
  rw [complement_jacobian, ← coe_eval₂Hom, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
      (congrArg (eval₂ f x) (pderiv_aeval_sum_inr c _ _)).trans (eval_matrix_subst f c x _))

theorem polynomial_relation_map {Φ : Type} {s : ℕ} {𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit} {c : γ → S} {T : Fin s
    → S} {Θ : S}
    {v : Φ → S}
    (h : PolynomialDifferential_3.satisfies_presentation_1 𝓜 c T Θ v) : PolynomialDifferential_3.satisfies_presentation_1 𝓜 (f ∘ c) (f ∘
        T) (f Θ) (f ∘ v) := by
  have root : ∀ a, f (eval_parameter_polynomial c T Θ a) = eval_parameter_polynomial (f ∘ c) (f ∘ T) (f Θ) a :=
      fun a => by
    rw [eval_parameter_polynomial, Polynomial.hom_eval₂, PolynomialAlgebra_2.comp_eval_nested]
    rfl
  exact ⟨map_eval_nested_mv_polynomial f c T _ ▸ h.1.map f, by rw [← root, h.2.1, map_zero],
    fun g => by rw [← root, ← h.2.2, map_mul, map_eval_nested_mv_polynomial]; rfl⟩

theorem witt_condition_base_change {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : vanishes_on_ideal I c) :
    vanishes_on_ideal I (f ∘ c) := fun g hg => by
  have := congrArg f.toIntAlgHom (h g hg)
  rwa [map_zero, comp_aeval_apply] at this

theorem eval_nested_rename_inl {σ ν : Type} (c : γ → S) (x : σ ⊕ ν → S) (R : MvPolynomial (γ ⊕ σ) ℤ) :
    eval_sum_vars c x (rename (Sum.map id .inl) R) = eval_sum_vars c (x ∘ .inl) R := by
  rw [eval_sum_vars, coe_eval₂Hom, eval₂_rename]
  exact congrArg (eval₂ _ · R) (funext fun v => by rcases v with v | v <;> rfl)

theorem nested_derivative_sum_eq {σ ν : Type} [Fintype σ] [Fintype ν] (c : γ → S) (x w : σ ⊕ ν → S)
    (R : MvPolynomial (γ ⊕ σ) ℤ) :
    ∑ l, eval_sum_vars c x (pderiv (.inr l) (rename (Sum.map id .inl) R)) * w l =
      ∑ l, eval_sum_vars c (x ∘ .inl) (pderiv (.inr l) R) * w (.inl l) := by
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
    (∀ j, P j.castSucc * π j = P j.succ) → P 0 * ∏ j, π j = P (Fin.last r)
  | 0, P, _, _ => by simp
  | r + 1, P, π, h => by
    rw [Fin.prod_univ_castSucc, ← mul_assoc, show P 0 = (P ∘ Fin.castSucc) 0 from rfl,
      telescope (P ∘ Fin.castSucc) (fun j => π j.castSucc) fun j => h j.castSucc]
    exact h (Fin.last r)
end ValuationRingParametrization

theorem exists_weight_filtration_lift (hS : PolynomialAlgebra_2.polynomial_model_condition_3) {p : ℕ} [Fact p.Prime] {K ζ : Type} [Field K]
    [CharP K p]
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
      (ev K (fun _ : ζ => n) z : (Pol_101 K fun _ : ζ => n) →+* S) (exists_universal_support_polynomial p (fun _ : ζ => n) K v.1.1)) =
      WittVector.truncate n (z v.1.1) := TruncatedWittVector.ext fun j => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, exists_universal_support_polynomial,
        WittVector.coeff_mk, dif_pos j.2]
    exact aeval_X _ _
  refine (WittVector.coeff_truncate _ ⟨_, v.2⟩).symm.trans
      (Eq.trans ?_ (WittVector.coeff_truncate _ ⟨_, v.2⟩))
  rw [WittCoordinateLift.map, map_mul, map_intCast, map_mul, map_mul, e]

section indexed_field_extension_principle
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}

omit [DecidableEq σ] in
theorem tangent_eq_zero_of_etale {γ : Type} {c : γ → L} {x w : σ ⊕ Fin r → L}
    {ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ}
    (blo_104 : IsUnit (eval x (complement_jacobian
             fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)))) (h₀ : ∀ i, w (.inl i) = 0)
    (h : ∀ i, ∑ l, eval_sum_vars c x (pderiv (.inr l) (ρ i)) * w l = 0) : w = 0 := by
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

omit [Fintype σ] in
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
      c (i.natAdd s), c₁, fun i hi => c₂ _ (by simpa using hi), fun l => Eq.trans (b := C l) ?_ ?_⟩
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
        zpow_one, ne_eq, not_true, and_false, if_false] at h₁ h₂ h₃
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
          simp only [hk, hl, h, true_and, if_true, if_false, not_false_eq_true, zpow_zero] <;>
              field_simp <;> ring
      · rw [if_neg hk] at he
        simp only [hk, he, false_and, if_false]
        field_simp
        ring
    · rw [hC, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hb, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm, Finset.sum_comm (γ := Fin s)]
      rcases l with l | l <;> simp
end indexed_field_extension_principle

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
