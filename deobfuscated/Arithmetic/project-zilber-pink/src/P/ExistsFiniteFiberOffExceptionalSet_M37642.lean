import P.AnalyticParametrization_M78877
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.LeExpandedBoundOfLevelLe_M09462
import P.WeightedMonomialMem_M87958
import P.ExistsAlgClosedValuationExtension_M61630

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.IntegralPolynomials_1
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra Matrix MvPolynomial AckermannBounds_1
attribute [local irreducible] exists_uniform_valuation_bound_of_is_algebraic
variable {R R' : ℕ} {V V' : ValuationSubring ℂ} {κ ι : Type}
section
variable {α β γ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℂ γ] {a a' : α}
def EtaleSolution (V : ValuationSubring ℂ) (a : α) (V' : ValuationSubring ℂ) (a' : α) : Prop := ∀ i j : Option (WeightedAutomorphyFactor.ι ℂ α),
  V.valuation (i.elim 1 (WeightedAutomorphyFactor.e a)) ≤ V.valuation (j.elim 1 (WeightedAutomorphyFactor.e a)) ↔ V'.valuation (i.elim 1 (WeightedAutomorphyFactor.e a')) ≤ V'.valuation (j.elim 1 (WeightedAutomorphyFactor.e a'))
def projections_preserve_neg_eigenspace (χ : Finset (κ →₀ ℕ)) (V : ValuationSubring ℂ) (w : κ → ℂ) : Prop := (∀ i, V.valuation (w i) ≤ V.valuation 1) ∧
  ∃ c ∈ χ, ∀ i ∈ c.support, V.valuation 1 ≤ V.valuation (w i)
theorem EtaleSolution.exists_denominator_dual_derivation_basis (h : EtaleSolution V a V' a') (χ : Finset (κ →₀ ℕ)) (k : κ → WeightedAutomorphyFactor.ι ℂ α) : projections_preserve_neg_eigenspace χ V (WeightedAutomorphyFactor.e a ∘ k) ↔ projections_preserve_neg_eigenspace χ V' (WeightedAutomorphyFactor.e a' ∘ k) :=
  (forall_congr' fun i => h (some (k i)) none).and (exists_congr fun _ => and_congr_right' (forall₂_congr fun i _ => h none (some (k i))))
theorem trdeg_of_independent_coordinate_polynomials (b : ContainsSpecialLinear_1 R) (c : smooth_transition_chain_rule ℂ α ≤ R) {G : α → Prop} (g : bounded_automorphy_condition R G) {Φ : ValuationSubring ℂ → α → Prop}
    (φ : ∀ V a V' a', EtaleSolution V a V' a' → Φ V a → Φ V' a') (h : eventual_valuation_property fun _ V => ∀ a, G a → Φ V a) : Ab (A 2 R) fun _ V => ∀ a, G a → Φ V a := by
  have l := le_expanded_bound_of_level_le 1 R
  have b' : 65536 ≤ R := b
  refine K.box_parametrization_principle.valuation_bound_of_derivation_basis _ (fun V _ => ∀ a, G a → Φ V a) (b'.trans (le_expanded_bound_of_level_le 2 R)) (fun w _ w' _ e s a' u => ?_) fun n => ?_
  · obtain ⟨a, e⟩ := K.box_parametrization_principle.complex_automorphic_norm_spec Unit α (A 1 R) (b'.trans l) (Nat.zero_le _) (c.trans l) w' () w () (fun P Q p q => (e P Q p q).symm) a'
    replace e : Eqv complex_automorphic_norm (A 1 R) w' a' w a := equiv_snd_1 (a := ((), a')) (a' := ((), a)) e
    have k : ∀ i : Option (WeightedAutomorphyFactor.ι ℂ α), ZeroFreePolydisc (A 1 R) (i.elim (C ((1 : ℤ) : ℂ)) X : MvPolynomial _ ℂ) ∧
        ∀ a : α, PolynomialMethods.ev a (i.elim (C ((1 : ℤ) : ℂ)) X) = i.elim 1 (WeightedAutomorphyFactor.e a) := by
      rintro (_ | i)
      exacts [⟨zero_free_polydisc_const (exists_int_eq_coordinate (abs_le.2 ⟨by omega, by omega⟩) (by omega)), fun _ => by simp [PolynomialMethods.ev]⟩, ⟨zero_free_polydisc_variable (by omega) i, fun _ => eval_X _⟩]
    refine φ _ a _ a' (fun i j => ?_) (s a (g () a' () a (fun P Q p q => ?_) u))
    · rw [← (k i).2, ← (k i).2, ← (k j).2, ← (k j).2]; exact (e _ _ (k i).1 (k j).1).symm
    · simpa [complex_automorphic_norm, period_point_functional, PolynomialMethods.ev, sub_eq_zero] using e _ _ (closed_projective_embedding_mono (estimate_le_of_index_le.zero_free_polydisc_sub p q (by omega)) (special_linear_small_rank b)) (zero_free_polydisc_const (zero_is_dependent (by omega)))
  obtain ⟨N, o, h⟩ := h
  obtain ⟨p, u, v⟩ := Nat.exists_infinite_primes (n + N + 1)
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 v.ne_zero)).2 (Nat.prime_iff_prime_int.1 v)
  obtain ⟨W, w⟩ := dist_le_of_observable_family_close.T.exists_alg_closed_valuation_extension (Int.castRingHom ℂ).injective_int (.span {(p : ℤ)})
  replace w : W.valuation p < 1 := by simpa using (w p).2.2 (Ideal.mem_span_singleton_self _)
  exact ⟨p, v, by omega, W, w, h p v (Nat.not_dvd_of_pos_of_lt o (by omega)) W w⟩
theorem arithmetic_projector_data_mono {b : β} (h : ArithmeticProjectorData ℂ R a b) (l : R ≤ R') : ArithmeticProjectorData ℂ R' a b := fun j => (h j).imp fun _ h => ⟨closed_projective_embedding_mono h.1 l, h.2⟩
theorem projector_data_prod_left {b : β} {c : γ} (h : ArithmeticProjectorData ℂ R b c) : ArithmeticProjectorData ℂ R (a, b) c := fun j => by
  obtain ⟨P, p, q, t, u⟩ := h j
  have e : ∀ t : ℂ, PolynomialMethods.ev ((a, b), t) (rename (Sum.map .inr id) P) = PolynomialMethods.ev (b, t) P := fun t =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  exact ⟨_, zero_free_polydisc_rename (Sum.inr_injective.sumMap Function.injective_id) p, (e _).trans q, t, (e t).trans_ne u⟩
theorem dimension_complex_pi [Fintype κ] : smooth_transition_chain_rule ℂ (κ → ℂ) = Fintype.card κ := (Fintype.card_prod κ Unit).trans (by simp)
theorem product_space_complexity_bound [Fintype κ] [Fintype ι] (p : Fintype.card κ ≤ R) (q : Fintype.card ι ≤ R) : smooth_transition_chain_rule ℂ ((κ → ℂ) × (ι → ℂ)) ≤ A 1 R :=
  (Fintype.card_sum.trans_le (add_le_add (dimension_complex_pi.trans_le p) (dimension_complex_pi.trans_le q))).trans
    (le_trans (by omega) ((estimate_le_of_index_le.determinant_equations_of_local_bounds le_rfl).trans (ack_le_ack (by omega) (le_refl R))))
end
theorem ab_mono {P} (h : Ab R P) (l : R ≤ R') : Ab R' P := fun p a b => h p a (l.trans_lt b)
variable {T T₁ : CompatibleLevelOperators} {m m' : T.PadicComplexRealization} {f : T.R} {x : T.X}
theorem integer_exponent_data_mono (h : integer_exponent_data m R) (l : R ≤ R') : integer_exponent_data m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun _ _ _ _ e => h.2.2.2.2.2 _ _ _ _ (estimate_le_of_index_le.period_equiv_of_conjugate e l)⟩
theorem lowering_condition_mono (h : lowering_eq_inv_smul_raising m R f) (l : R ≤ R') : lowering_eq_inv_smul_raising m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨closed_projective_embedding_mono k.1 l, k.2⟩, h.2.2.2⟩
theorem witt_coordinate_lift_iff : m.WittCoordinateLift V x ↔ projections_preserve_neg_eigenspace m.χ V (smul_mixed_monomial_inl m x) := by
  simp only [projections_preserve_neg_eigenspace, map_one, PadicComplexRealization.WittCoordinateLift, ← V.valuation_le_one_iff]
  refine and_congr_right fun h => exists_congr fun c => and_congr_right' ?_
  simp only [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow]
  exact (Finset.prod_eq_one_iff_of_le_one' fun i _ => pow_le_one₀ zero_le' (h i)).trans (forall₂_congr fun i a =>
    (pow_eq_one_iff_of_nonneg zero_le' (Finsupp.mem_support_iff.1 a)).trans (h i).ge_iff_eq.symm)
theorem map_mem_generated_algebra {m₁ : T₁.PadicComplexRealization} (φ : T.R →ₐ[Alg_100] T₁.R) (a : ∀ i, φ (m.z i) ∈ m₁.B V ⊥) (h : f ∈ m.B V ⊥) : φ f ∈ m₁.B V ⊥ :=
  have k : ∀ f ∈ m.A V ⊤, φ f ∈ m₁.B V ⊥ := m.generated_subring_le (S := (m₁.B V ⊥).comap (φ : T.R →+* T₁.R))
    (fun c h => show φ _ ∈ m₁.B V ⊥ from φ.commutes c ▸ m₁.top_bound_le_subgroup_bound bot_le (m₁.derivation_variable_mem_supported h)) a
  m₁.sum_smul_div_pow_mem.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.sum_smul_div_pow_mem.1 h).2.map_of_comp_eq (((φ : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.sum_smul_div_pow_mem.1 (k _ b.2)).2)
      (φ : T.R →+* T₁.R) rfl)⟩
theorem commute_or_bounded_common_multiple (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
theorem eval_inv_action (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.eval_smul_transform g, commute_or_bounded_common_multiple]
theorem exi_113 (m : T.PadicComplexRealization) (f : T.R) (x : T.X) : {b | ∃ y, smul_mixed_monomial_inl m y = smul_mixed_monomial_inl m x ∧ T.ev y f = b}.Finite := by
  obtain ⟨P, a, b, c⟩ := m.alg_hom_eq_of_separable_pow f
  refine (Polynomial.finite_setOf_isRoot (a.map (T.ev x : T.R →+* ℂ)).ne_zero).subset ?_
  rintro _ ⟨y, e, rfl⟩
  rw [show P.map (T.ev x : T.R →+* ℂ) = P.map (T.ev y : T.R →+* ℂ) from Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x) (T.ev y)) (by rintro _ ⟨i, rfl⟩; exact (congrFun e i).symm) ((m.full _).1 (c n).1)]
  exact Polynomial.IsRoot.map b
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F)
include g
theorem estimate_of_bounded_index (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (valuation_bound_mono_3 h x).trans (g.le x)
theorem projection_sum_smul_eq_self (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ mem_succ_of_bounded_iteration F R := Function.monotone_iterate_of_id_le (estimate_of_bounded_index g 0) h R
theorem transfer_invariant_valuation_predicate (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1 F) (h : integer_exponent_data m R) [Fintype ι] (u : ι → T.R) (c : Fintype.card ι ≤ R) (s : ∀ i, lowering_eq_inv_smul_raising m R (u i))
    (Φ : ValuationSubring ℂ → (m.κ → ℂ) × (ι → ℂ) → Prop) (φ : ∀ V a V' a', EtaleSolution V a V' a' → Φ V a → Φ V' a')
    (a : eventual_valuation_property fun _ V => ∀ x, Φ V (smul_mixed_monomial_inl m x, fun i => T.ev x (u i))) : Ab (F (F R)) fun _ V => ∀ x, Φ V (smul_mixed_monomial_inl m x, fun i => T.ev x (u i)) :=
  fun p b d V e x => ab_mono (trdeg_of_independent_coordinate_polynomials (le_trans h.1 (estimate_of_bounded_index g 0 R)) ((product_space_complexity_bound h.2.1 c).trans (estimate_of_bounded_index g 1 R)) (invariant_eq_prod_one_sub_sq T m R h ι u c s) φ
    (ExtensionValuation_1.algebraic_adjoin_of_subset a fun _ _ k => Set.forall_mem_range.2 k)) (estimate_of_bounded_index g 2 _) p b d V e _ ⟨x, rfl⟩
theorem exists_uniform_lattice_bound_1 (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1 F) : theta_stabilizer_action_norm_bound (mem_succ_of_bounded_iteration F) := fun T m R h ι _ f u c a b P e o => by
  subst e
  exact ab_mono (transfer_invariant_valuation_predicate g invariant_eq_prod_one_sub_sq (integer_exponent_data_mono h (estimate_of_bounded_index g 0 R)) (fun o : Option ι => o.elim f u) (Fintype.card_option.trans_le
    ((c.trans_lt (lt_ack_right 6 R)).trans_le (estimate_of_bounded_index g 1 R))) (by rintro (_ | i); exacts [lowering_condition_mono a (estimate_of_bounded_index g 0 R), lowering_condition_mono (b i) (estimate_of_bounded_index g 0 R)])
    (fun V w => ∃ i, V.valuation (w.2 none) ≤ V.valuation (w.2 (some i)))
    (fun _ _ _ _ k => .imp fun i => (k (some (.inr (none, ()))) (some (.inr (some i, ())))).1) o) (projection_sum_smul_eq_self g 3)
theorem weighted_monomial_mem (subgroup_image_eq_orbit : finite_scale_index.ValuationLinearAlgebra.tagged_matrix_inverse_separation_condition) (en : local_field_valuation_condition_2 F) (invariant_eq_prod_one_sub_sq : graded_vanishing_filtration_bound_1 F) : M.tagged_matrix_inverse_separation_condition (mem_succ_of_bounded_iteration F) := fun T₁ m₁ R h T m L h' l p a b V c => by
  have e : ∀ V y j, (∃ t : ℂˣ, t.1 = L.s j y ∧ m.WittCoordinateLift V (t • L.l y)) ↔ projections_preserve_neg_eigenspace m.χ V fun i => T₁.ev y (L.lam j (m.z i)) := fun V y j => by
    refine ⟨fun ⟨t, u, v⟩ => by simp only [ExtensionValuation_1.eval_lift_eq_eval_smul L u]; exact witt_coordinate_lift_iff.1 v, fun v => ?_⟩
    obtain ⟨c, u, w⟩ := v.2
    obtain ⟨i, k⟩ := Finsupp.support_nonempty_iff.2 fun o : c = 0 => m.common_positive_degree.1.ne' ((m.common_positive_degree.2 c u).symm.trans (by rw [o, map_zero]))
    have n : L.s j y ≠ 0 := fun o => by simpa [(L.ev.2 j 1 _ (m.map_zeta_ratio_inv_action i)).2 y, o] using w i k
    simp only [ExtensionValuation_1.eval_lift_eq_eval_smul L (t := .mk0 _ n) rfl] at v
    exact ⟨.mk0 _ n, rfl, witt_coordinate_lift_iff.2 v⟩
  refine ⟨fun j f => map_mem_generated_algebra _ fun i => ab_mono ((en T₁ m₁ R h _).2 (l.2 j i)).2.1 (projection_sum_smul_eq_self g 0) p a b V c, fun y k => ?_⟩
  exact (ab_mono (transfer_invariant_valuation_predicate g invariant_eq_prod_one_sub_sq (integer_exponent_data_mono h (estimate_of_bounded_index g 0 R)) (fun i : Fin L.N × m.κ => L.lam i.1 (m.z i.2)) ((Fintype.card_prod _ _).trans_le
    ((estimate_le_of_index_le.mul_le_pow_add ((Fintype.card_fin _).trans_le l.1) h'.2.1).trans ((special_linear_small_rank (k := 1) h.1).trans (estimate_of_bounded_index g 1 R))))
    (fun i => lowering_condition_mono (l.2 i.1 i.2) (estimate_of_bounded_index g 0 R)) (fun V w => projections_preserve_neg_eigenspace m₁.χ V w.1 → ∃ j, projections_preserve_neg_eigenspace m.χ V fun i => w.2 (j, i))
    (fun _ _ _ _ k u v => (u ((k.exists_denominator_dual_derivation_basis _ fun i => .inl (i, ())).2 v)).imp fun j => (k.exists_denominator_dual_derivation_basis _ fun i => .inr ((j, i), ())).1)
    (ExtensionValuation_1.algebraic_adjoin_of_subset (subgroup_image_eq_orbit T T₁ m m₁ L).1 fun _ V k y u => (k.2 y (witt_coordinate_lift_iff.2 u)).imp fun j => (e V y j).1)) (projection_sum_smul_eq_self g 3) p a b V c y
      (witt_coordinate_lift_iff.1 k)).imp fun j => (e V y j).2
end PolynomialMethods.M.IntegralPolynomials_1
