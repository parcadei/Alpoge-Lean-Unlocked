import P.FormHeightBound_M58243
import P.MapEvalNestedMvPolynomial_M23190
import P.SubstRenameInl_M19351

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.CoprimeHeightEstimates
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.RelativeForm_1 (EtaleSolution)
open TrivSqZeroExt

private theorem fst_eval_integer_polynomial {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem snd_eval_eq_derivative_sum {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, fst_eval_integer_polynomial, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem dual_number_polynomial_eval {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (eval_polynomial_mv_polynomial c t θ P).fst = eval_polynomial_mv_polynomial (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  ArithmeticPolynomials_8.derivation_eval_nested_polynomial (fstHom F F F).toRingHom c t θ P

private theorem coeff_pderiv_add {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem coeff_pderiv_monomial {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem dual_number_taylor_formula {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (eval_polynomial_mv_polynomial c t θ P).snd = ∑ k, (Sum.elim c t k).snd * eval_polynomial_mv_polynomial (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      eval_polynomial_mv_polynomial (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (eval_nested_mv_polynomial c t a).fst = eval_nested_mv_polynomial (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [eval_nested_mv_polynomial, coe_eval₂Hom, fst_eval_integer_polynomial, hfst]; rfl
  have hB : ∀ a, (eval_nested_mv_polynomial c t a).snd =
      ∑ k, (Sum.elim c t k).snd * eval_nested_mv_polynomial (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [eval_nested_mv_polynomial, coe_eval₂Hom, snd_eval_eq_derivative_sum, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_polynomial_mv_polynomial, coeff_pderiv_add, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [eval_polynomial_mv_polynomial, coeff_pderiv_monomial, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem eval_nested_algebra_map {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_nested_mv_polynomial, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_nested_mv_polynomial, subst] at hp ⊢ <;> rw [hp]

private theorem eval_tangent_component {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (eval_nested_mv_polynomial (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [eval_nested_mv_polynomial, coe_eval₂Hom, snd_eval_eq_derivative_sum, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← ArithmeticPolynomials_8.subst_pderiv_right, ← eval_nested_algebra_map]
  simp [eval_nested_mv_polynomial]

private theorem aeval_pderiv_subst {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = eval_nested_mv_polynomial c y (pderiv (.inr m) P) := by
  rw [← ArithmeticPolynomials_8.subst_pderiv_right, ← eval_nested_algebra_map]
  rfl

theorem number_field_polynomial_estimate_50 : number_field_polynomial_condition_52 := by
  intro blo_104 F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj h_loc_14065 hreg h_loc_18213 hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨h_ne_zero_699, hW', eva_108⟩ := hreg
  set δ := -(∑ k, z k * eval_polynomial_mv_polynomial c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W)
  set packing_degree_bound_1 : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (packing_degree_bound_1 k).fst) = t := by funext k; simp [packing_degree_bound_1]
  have spe_100 : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ P).fst = eval_polynomial_mv_polynomial c t ϑ P := fun P => by
    rw [dual_number_polynomial_eval, e1, e2, spe_100]
  have hsnd : ∀ P, (eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ P).snd = 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z P := fun P => by
    have finite_prime_condition_of_max_valuation_diff : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) packing_degree_bound_1 k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, packing_degree_bound_1, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [dual_number_taylor_formula, e1, e2, spe_100]
    simp only [finite_prime_condition_of_max_valuation_diff, MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : eval_polynomial_mv_polynomial c t ϑ 𝒮.B ≠ 0 := fun h => eva_108 l (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h])
  have h_ne_zero_861 : eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) ≠ 0 := fun h => eva_108 l (by simp [MonicPolynomialSystem.exists_geometric_bound_of_generators, h])
  have hW : eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact h_ne_zero_699
    · rw [hsnd]; simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, snd_zero]; field_simp; ring
  have h_ne_zero_1238 : IsUnit (eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨h_loc_8005, hme_109⟩ := hyp _ packing_degree_bound_1 θ hW h_ne_zero_1238
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ (𝒮.A m) *
    Ring.inverse (eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ 𝒮.B)
  have h_loc_22259 : ∀ m, Y m * eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ 𝒮.B = eval_polynomial_mv_polynomial (algebraMap F _ ∘ c) packing_degree_bound_1 θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ h_ne_zero_1238
  have h_le_6454 : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (h_loc_22259 m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← h_loc_18213]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have h_le_5311 : ∀ m, x m * 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z 𝒮.B + u m * eval_polynomial_mv_polynomial c t ϑ 𝒮.B = 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (h_loc_22259 m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, h_le_6454] at h
    exact h
  have h_loc_2679 : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [h_le_6454]) (by simp [u])
  have h_loc_23 : ∀ i' ∉ Finset.univ.map (exists_embedding_transcendental_image 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (presentation_relation 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (h_loc_8005 i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change eval_nested_mv_polynomial _ Y _ = 0 at h
    rw [h_loc_2679] at h
    have h2 : eval_nested_mv_polynomial (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (presentation_relation 𝓛 i') = 0 := by
      rw [← h]
      simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← eval_tangent_component, h2, snd_zero]
  have h_mem_380 : ∀ i' ∉ Finset.univ.map (exists_embedding_transcendental_image 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (presentation_relation 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [exists_embedding_transcendental_image] using h)
      rw [show presentation_relation 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        NumberFieldForms.subst_rename_inl, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, aeval_pderiv_subst]
      rw [← (h_loc_14065.sequence_conditions i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show presentation_relation 𝓛 (.inr k) = 𝓛.ρ k from rfl, aeval_pderiv_subst]
      rw [← (h_loc_14065.sequence_conditions i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (blo_104 F σ r 𝓛 c₀ x V A h_loc_14065).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := hme_109 i'
      change Y _ = packing_degree_bound_1 i' at h
      simp only [Pi.sub_apply, u, h, packing_degree_bound_1, snd_add, snd_inl, snd_inr, zero_add]
      simp [exists_embedding_transcendental_image, h_loc_14065.exists_log_in_span, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h_loc_23 i' hi', h_mem_380 i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) / eval_polynomial_mv_polynomial c t ϑ 𝒮.B := by rw [← h_loc_18213]; rfl
  have h2 := h_le_5311 l
  rw [← hul, hxl] at *
  simp only [MonicPolynomialSystem.extended_substitution]
  field_simp at h2 ⊢
  linear_combination -h2

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
