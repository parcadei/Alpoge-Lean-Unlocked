module
public import P.EffectiveFormBoundMono_M69675
public import P.FgAdjoinAndIsTranscendenceBasis_M19469

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2

open MvPolynomial Matrix w_arith.V.EffectiveForm_1

abbrev Base (𝒞 : Cone) (τ : Type) : Type := (𝒞.θ ⊕ 𝒞.η) ⊕ (τ × (𝒞.θ ⊕ 𝒞.η))

def eval_cone_base {𝒞 : Cone} {τ S : Type} (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) : Base 𝒞 τ → S :=
  Sum.elim x fun q => v q.1 q.2

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialSystem 𝒞 g) {τ : Type} [DecidableEq τ]

def coordinate_relation_polynomial (a : 𝒞.θ) (t : τ) (e e' : 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  ∑ c, rename Sum.inl (𝓗.R a e e' c) * X (.inr (t, .inl c))

theorem frame_coordinate_relation {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ)
    (t : τ) (e e' : 𝓗.E) : aeval (eval_cone_base x v) (coordinate_relation_polynomial 𝓗 a t e e') = 𝓗.conjugate_dual_list_criterion x a (v t) e e' := by
  simp [coordinate_relation_polynomial, ConePolynomialSystem.conjugate_dual_list_criterion, eval_cone_base, aeval_rename]

variable (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (projections_preserve_neg_eigenspace : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

def variable_substitution_1 (j : Fin g) (q : τ × 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ := coordinate_relation_polynomial 𝓗 a₀ q.1 (E₀ j) q.2

def one_or_variable_of_coordinate (e : 𝓗.E) (j : Fin g) : MvPolynomial (Base 𝒞 τ) ℤ := rename Sum.inl (𝓗.D (Function.update E₀ j e))

def base_relation_polynomial : MvPolynomial (Base 𝒞 τ) ℤ := (selected_minor (variable_substitution_1 𝓗 a₀ E₀) col σ).det

def indexed_polynomial_family (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => Sum.elim (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ) (fun i => one_or_variable_of_coordinate 𝓗 E₀ (I i)) a
    (σ b)).det

abbrev Variants_1 (𝓗 : ConePolynomialSystem 𝒞 g) (k : ℕ) : Type :=
  (Fin (g - k) × Fin g) ⊕ (Fin k → 𝓗.E) ⊕ ((Fin g → 𝓗.E) × 𝒞.Φ) ⊕ 𝒞.θ ⊕ Unit

def indexed_auxiliary_polynomial : Variants_1 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl (i, j) => complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j
  | .inr (.inl I) => rename Sum.inl (𝓗.D E₀) * indexed_polynomial_family 𝓗 a₀ E₀ col σ I
  | .inr (.inr (.inl q)) => rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))
  | .inr (.inr (.inr _)) => 1

def weighted_chart_substitution : Variants_1 𝓗 k → MvPolynomial (Base 𝒞 τ) ℤ
  | .inl _ => base_relation_polynomial 𝓗 a₀ E₀ col σ
  | .inr (.inl _) => base_relation_polynomial 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl c))) => rename (fun o : Option τ => .inl (.inl (o.elim c T))) (pderiv none (projections_preserve_neg_eigenspace c))
  | .inr (.inr (.inr (.inr _))) => rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)

def extend_base_weights {K : Type} [Field K] (w₀ : Base 𝒞 τ → K) : Base 𝒞 τ ⊕ Variants_1 𝓗 k → K :=
  Sum.elim w₀ fun j =>
    aeval w₀ (indexed_auxiliary_polynomial 𝓗 a₀ E₀ col σ j) / aeval w₀ (weighted_chart_substitution 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f j)

theorem minor_entry_specialization {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) (i : Fin (g - k)) (j : Fin g) :
    aeval w₀ (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j) =
      complementary_minor_entry (fun j q => aeval w₀ (variable_substitution_1 𝓗 a₀ E₀ j q)) col σ i j := by
  simpa using map_complementary_minor_entry (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (variable_substitution_1 𝓗 a₀ E₀)
    col σ i j

theorem selected_minor_det_specialization {K : Type} [CommRing K] (w₀ : Base 𝒞 τ → K) :
    aeval w₀ (base_relation_polynomial 𝓗 a₀ E₀ col σ) = (selected_minor (fun j q => aeval w₀ (variable_substitution_1 𝓗 a₀ E₀ j q)) col σ).det := by
  rw [base_relation_polynomial]
  simpa using map_selected_minor_det (aeval w₀ : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom (variable_substitution_1 𝓗 a₀ E₀)
    col σ

def derivation_minor_term (E : FinitelyIndexedField) [DecidableEq E.τ] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (aev_100 : E.τ → Derivation ℚ E.K E.K)
    (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → E.τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
    (T : E.τ → 𝒞.θ) (projections_preserve_neg_eigenspace : 𝒞.θ → MvPolynomial (Option E.τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)
    (hopen : 𝓗.parameter_solution_condition w) (bounded_field_representation_one : w (.inl a₀) = 1) (hme_109 : ∀ t, w (.inl (T t)) = E.y t)
    (h_loc_16134 : ∀ t t', aev_100 t (E.y t') = if t = t' then 1 else 0) (hP : aeval w (𝓗.D E₀) ≠ 0)
    (hμ : aeval (eval_cone_base w fun t l => aev_100 t (w l)) (base_relation_polynomial 𝓗 a₀ E₀ col σ) ≠ 0)
    (exists_det_difference_representation : ∀ i q, ∑ j, aeval (eval_cone_base w fun t l => aev_100 t (w l)) (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j) *
      aeval (eval_cone_base w fun t l => aev_100 t (w l)) (variable_substitution_1 𝓗 a₀ E₀ j q) = 0)
    (hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0)
    (hPc : ∀ c, aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (projections_preserve_neg_eigenspace c) = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (projections_preserve_neg_eigenspace c)) ≠ 0) :
    ConeTangentCoordinates 𝓗 σ (extend_base_weights 𝓗 a₀ E₀ col σ T projections_preserve_neg_eigenspace α f (eval_cone_base w fun t l => aev_100 t (w l))) E.τ where
  point l := .inl (.inl l)
  free := T
  tangent t l := .inl (.inr (t, l))
  frame := E₀
  ν i j := .inr (.inl (i, j))
  u I := .inr (.inr (.inl I))
  target q := .inr (.inr (.inr (.inl q)))
  relations G hG := hopen.1 G hG
  units := by
    show ∃ α f, coordinate_family_relation _ (aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀))
    refine ⟨α, f, hunit, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inr ())))), ?_⟩⟩
    show aeval (eval_cone_base w fun s l => aev_100 s (w l)) 1 / aeval (eval_cone_base w fun s l => aev_100 s (w l)) (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) = _
    rw [map_one, aeval_rename, one_div]
    rfl
  isTangent t := by
    show ∀ G ∈ 𝒞.I, ∑ l, aev_100 t (w l) * aeval w (pderiv l G) = 0
    intro G hG
    have h := w_arith.V.ValuationIntegralityCriterion.Fra_100.derivation_mv_polynomial_aeval (aev_100 t) w G
    rw [hopen.1 G hG, map_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  simple c := by
    refine ⟨projections_preserve_neg_eigenspace c, ?_⟩
    intro z
    have hz : z = fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hme_109 t
    rw [hz]
    refine ⟨(hPc c).1, ⟨(hPc c).2, Subring.subset_closure ⟨.inr (.inr (.inr (.inr (.inl c)))), ?_⟩⟩, fun t => ?_⟩
    · show aeval (eval_cone_base w fun s l => aev_100 s (w l)) 1 / aeval (eval_cone_base w fun s l => aev_100 s (w l)) (rename (fun o : Option E.τ => .inl (.inl (o.elim c T))) (pderiv none (projections_preserve_neg_eigenspace c))) = _
      have hF : ((eval_cone_base w fun s l => aev_100 s (w l)) ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact hme_109 t
      rw [map_one, aeval_rename, one_div, hF]
    · show aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none (projections_preserve_neg_eigenspace c)) * aev_100 t (w (.inl c)) +
        aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv (some t) (projections_preserve_neg_eigenspace c)) = 0
      have h := w_arith.V.ValuationIntegralityCriterion.Fra_100.derivation_mv_polynomial_aeval (aev_100 t) (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (projections_preserve_neg_eigenspace c)
      rw [(hPc c).1, map_zero, Fintype.sum_option] at h
      simp only [Option.elim_none, Option.elim_some, h_loc_16134, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at h
      exact h.symm
  kernel := by
    refine ⟨a₀, bounded_field_representation_one, fun i t e => ?_⟩
    show ∑ j, aeval (eval_cone_base w fun s l => aev_100 s (w l)) (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j) / aeval (eval_cone_base w fun s l => aev_100 s (w l)) (base_relation_polynomial 𝓗 a₀ E₀ col σ) *
      𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 t (w l)) (E₀ j) e = 0
    have h_loc_7251 : ∀ j, 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 t (w l)) (E₀ j) e = aeval (eval_cone_base w fun s l => aev_100 s (w l)) (variable_substitution_1 𝓗 a₀ E₀ j (t, e)) :=
      fun j => (frame_coordinate_relation 𝓗 w (fun s l => aev_100 s (w l)) a₀ t (E₀ j) e).symm
    simp only [h_loc_7251, div_mul_eq_mul_div, ← Finset.sum_div, exists_det_difference_representation, zero_div]
  split i i' := by
    show aeval (eval_cone_base w fun s l => aev_100 s (w l)) (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i (σ (.inl i'))) /
      aeval (eval_cone_base w fun s l => aev_100 s (w l)) (base_relation_polynomial 𝓗 a₀ E₀ col σ) = if i = i' then 1 else 0
    simp only [complementary_minor_entry, Equiv.symm_apply_apply, Sum.elim_inl]
    split_ifs with h
    · exact div_self (by simpa [base_relation_polynomial] using hμ)
    · simp
  u_eq I := by
    show aeval w (𝓗.D E₀) ^ k * (aeval (eval_cone_base w fun s l => aev_100 s (w l)) (rename Sum.inl (𝓗.D E₀) * indexed_polynomial_family 𝓗 a₀ E₀ col σ I) /
      aeval (eval_cone_base w fun s l => aev_100 s (w l)) (base_relation_polynomial 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k)) =
      aeval w (𝓗.D E₀) * (Matrix.of fun a b => Sum.elim (fun i j => aeval (eval_cone_base w fun s l => aev_100 s (w l))
        (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j) / aeval (eval_cone_base w fun s l => aev_100 s (w l)) (base_relation_polynomial 𝓗 a₀ E₀ col σ))
        (fun i j => 𝓗.exists_torsion_scalar_translate w E₀ (I i) j) a (σ b)).det
    have h_loc_2631 : aeval (eval_cone_base w fun s l => aev_100 s (w l)) (rename Sum.inl (𝓗.D E₀)) = aeval w (𝓗.D E₀) := by
      rw [aeval_rename]
      rfl
    have hN : aeval (eval_cone_base w fun s l => aev_100 s (w l)) (indexed_polynomial_family 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
        (fun i j => aeval (eval_cone_base w fun s l => aev_100 s (w l)) (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ i j))
        (fun i j => 𝓗.exists_torsion_scalar_translate w E₀ (I i) j) a (σ b)).det := by
      have h := RingHom.map_det (aeval (eval_cone_base w fun s l => aev_100 s (w l)) : MvPolynomial (Base 𝒞 E.τ) ℤ →ₐ[ℤ] E.K).toRingHom
        (Matrix.of fun a b => Sum.elim (complementary_minor_entry (variable_substitution_1 𝓗 a₀ E₀) col σ)
          (fun i => one_or_variable_of_coordinate 𝓗 E₀ (I i)) a (σ b))
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      rw [indexed_polynomial_family, h]
      congr 1
      ext a b
      rcases a with i | i
      · simp [RingHom.mapMatrix_apply]
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, one_or_variable_of_coordinate,
          ConePolynomialSystem.exists_torsion_scalar_translate, RingHom.coe_coe, aeval_rename]
        rfl
    rw [map_mul, map_mul, map_pow, map_pow, h_loc_2631, hN, ← det_div_rows_mul_pow σ _ _ hμ]
    field_simp
  target_eq q := by
    show aeval (eval_cone_base w fun s l => aev_100 s (w l)) (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval (eval_cone_base w fun s l => aev_100 s (w l)) 1 = _
    rw [map_one, div_one, aeval_rename]
    rfl

end w_arith.AbelianHeights_1.GradedOperatorExpansion.cone_polynomial_condition_2
