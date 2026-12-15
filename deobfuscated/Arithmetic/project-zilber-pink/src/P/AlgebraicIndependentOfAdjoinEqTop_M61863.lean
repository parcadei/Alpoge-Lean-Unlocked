import P.ContDiffAtSmulFderivApply_M33808
import P.IsIntegralOfPrimeLocalTests_M78918
import P.EventuallyReduceMulSpanPow_M94571

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.RationalSymplecticTransport
open Matrix MvPolynomial finite_scale_index.W.IntegralPolynomials_2 finite_scale_index.polynomial_differential_condition_15.K
open W (BoundedAlgebraicInteger bounded_complex_family BoundedArithmeticTheta compatible_level_coordinates coordinate_set_bound_1)
variable {A κ : Type} {Y : Set A} {k k' : ℕ} {a : A → κ → ℂ} {f : A → ℂ}

def le_iterate_succ_of_le_cube (Y : Set A) (k : ℕ) (f : A → ℂ) : Y → Polynomial ℂ := fun y => Polynomial.X ^ k * Polynomial.C (f y)
theorem exists_local_pairing_coordinates (h : W.Int Y Set.univ k f a) : IsIntegral (con_100 Y 1 a).range (le_iterate_succ_of_le_cube Y k f) :=
  let ⟨P, m, e⟩ := exists_monic_relation_scaled_coordinates h; ⟨P.map (con_100 Y 1 a).rangeRestrict.toRingHom, m.map _, (Polynomial.eval₂_map _ _ _).trans e⟩
theorem derivative_of_vanishing_curve (h : IsIntegral (con_100 Y 1 a).range (le_iterate_succ_of_le_cube Y k f)) : W.Int Y Set.univ k f a := by
  obtain ⟨p, hp, he⟩ := h
  choose q hq using fun m => (p.coeff m).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, Finset.sum_range] at he
  generalize p.natDegree = N at he
  have lt := Polynomial.degree_sum_fin_lt fun m : Fin N => homogeneousComponent ((N - m) * k) (q m)
  refine ⟨_, Polynomial.monic_X_pow_add lt, fun m => ⟨?_, fun _ => trivial⟩, fun y hy => ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow, Polynomial.coeff_add,
      Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    refine .add ?_ (.sum _ _ _ fun i _ => ?_)
    · split_ifs with e
      exacts [by simpa [e] using isHomogeneous_one κ ℂ, isHomogeneous_zero _ _ _]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with e
      exacts [e ▸ homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · have := congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff (N * k)) he
    simp only [Pi.add_apply, Finset.sum_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Pi.mul_apply, Pi.pow_apply, le_iterate_succ_of_le_cube, mul_pow,
      ← pow_mul, ← Polynomial.C_pow, ← mul_assoc, Polynomial.coeff_mul_C, mul_comm k, Polynomial.coeff_X_pow_self, one_mul] at this
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    refine (add_comm _ _).trans (Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_)) this)
    rw [show N * k = (N - m) * k + m * k by rw [← add_mul, Nat.sub_add_cancel m.2.le], Polynomial.coeff_mul_X_pow]
    exact (cone_coeff_eq_eval_weighted_component Y 1 a (q m) ⟨y, hy⟩ _).symm.trans (congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff _) (hq m))
theorem integrality_of_scaled_linear_expression {r : ℕ} {u : A → Fin r → ℂ} (h : ∀ l, W.Int Y Set.univ k (u · l) a) {c : ℂ} (c0 : c ≠ 0) {x} (e : ∀ y ∈ Y, c * f y = x ⬝ᵥ u y) :
    W.Int Y Set.univ k f a := derivative_of_vanishing_curve <| by
  convert IsIntegral.sum (s := Finset.univ) _ fun l _ => (exists_local_pairing_coordinates (h l)).smul (c⁻¹ * x l) using 1
  funext y
  simp only [le_iterate_succ_of_le_cube, (eq_inv_mul_iff_mul_eq₀ c0).2 (e y y.2), dotProduct, Finset.mul_sum, map_sum, Finset.sum_apply, Pi.smul_apply,
    Polynomial.smul_eq_C_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem int_smul_of_ne_zero (h : W.Int Y Set.univ k f a) {ρ : ℂ} (n : ρ ≠ 0) : W.Int Y Set.univ k f fun y => ρ • a y := by
  obtain ⟨P, m, h, e⟩ := h
  refine ⟨P.map (aeval fun o => C ρ⁻¹ * X o : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, m.map _, fun j => ⟨?_, fun _ => trivial⟩, fun y u => ?_⟩
  · rw [m.natDegree_map, Polynomial.coeff_map]
    exact one_mul (_ * k) ▸ (h j).1.aeval _ fun o => isHomogeneous_C_mul_X _ o
  · rw [Polynomial.eval₂_map, ← e y u]
    congr 1
    exact ringHom_ext (by simp) (by simp [n])
theorem eq_zero_of_int_and_vanishing (h : W.Int Y Set.univ k f a) (com_109 : 0 < k) {y : A} (u : y ∈ Y) (z : a y = 0) : f y = 0 := by
  obtain ⟨P, m, h, e⟩ := h
  have := e y u
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, z, Finset.sum_eq_zero fun j l =>
    mul_eq_zero_of_left ((RingHom.congr_fun eval_zero _).trans ((h j).1.coeff_eq_zero (by
      rw [map_zero]; exact (Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 l)) com_109).ne))) _, zero_add] at this
  exact pow_eq_zero_iff'.1 this |>.1
theorem exists_independent_subfamily_span_eq {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] {e : ℕ} {x : κ → R} {F : Fin e → R} (i : AlgebraicIndependent ℂ F)
    (h : ∀ r : R, IsIntegral (Algebra.adjoin ℂ (Set.range x)) r) : ∃ J : Fin e → κ, AlgebraicIndependent ℂ fun j => x (J j) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) R := ⟨fun r => (h r).isAlgebraic⟩
  obtain ⟨t, residue_approximation_of_discrete_norm, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 (i.cardinalMk_le_trdeg.trans ht.cardinalMk_eq_trdeg.ge)
  choose J blo_104 using fun j => residue_approximation_of_discrete_norm (ι j).2
  exact ⟨J, (funext blo_104).symm ▸ ht.1.comp ι ι.injective⟩
theorem algebraic_independent_of_adjoin_eq_top {e : ℕ} {b : A → Fin e → ℂ} (com_109 : 0 < k) (h_loc_20332 : 0 < k') (ne : Y.Nonempty)
    (ir : root_algebra_compatibility Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k) (hb : compatible_level_coordinates Y b)
    (hi : ∀ j, W.Int Y Set.univ k' (b · j ^ k) a) : ∃ J : Fin e → κ, compatible_level_coordinates Y fun y => a y ∘ J := by
  haveI := W.IntegralPolynomials_2.prime_quotient_substitution_relations ir ne
  set φ := con_100 Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k with h_loc_15386
  have ev : ∀ {τ : Type} (g : τ → κ ⊕ Fin e) P, (aeval (fun o => φ.rangeRestrict (X (g o))) P).1 = con_100 Y (Sum.elim 1 (fun _ => k') ∘ g)
      (fun y => Sum.elim (a y) (fun j => b y j ^ k) ∘ g) P := fun g P =>
    (comp_aeval_apply (fun o => φ.rangeRestrict (X (g o))) φ.range.val P).trans (congrArg (aeval · P) (funext fun o => aeval_X _ (g o)))
  have h_loc_19442 : AlgebraicIndependent ℂ fun j => φ.rangeRestrict (X (.inr j)) := algebraicIndependent_iff.2 fun P z => by
    have z : con_100 Y (fun _ => k') (fun y j => b y j ^ k) P = 0 := (ev .inr P).symm.trans (congrArg _ z)
    have c : ∀ y P, Polynomial.expand ℂ k' (con_100 Y 1 b (expand k P) y) = Polynomial.expand ℂ k (con_100 Y (fun _ => k') (fun y j => b y j ^ k) P y) :=
      fun y P => by
        induction P using MvPolynomial.induction_on with
        | C c => simp [con_100]
        | add _ _ i i' => simp only [map_add, Pi.add_apply, i, i']
        | mul_X _ j i => simp only [map_mul, Pi.mul_apply, i]; refine congrArg _ ?_; simp only [con_100, expand_X, map_pow, aeval_X, Pi.pow_apply, map_mul,
            Polynomial.expand_X, Polynomial.expand_C, Pi.one_apply]; ring
    refine expand_injective com_109 ((sum_homogeneousComponent _).symm.trans ((Finset.sum_eq_zero fun j _ => hb j _
      (homogeneousComponent_isHomogeneous _ _) fun y u => (cone_coeff_eq_eval_weighted_component Y 1 b _ ⟨y, u⟩ j).symm.trans ?_).trans (map_zero _).symm))
    rw [(Polynomial.expand_eq_zero h_loc_20332).1 ((c ⟨y, u⟩ P).trans (by rw [z, Pi.zero_apply, map_zero])), Polynomial.coeff_zero]
  set s := Set.range fun i => φ.rangeRestrict (X (.inl i))
  have it : ∀ x : φ.range, IsIntegral (Algebra.adjoin ℂ s) x := fun x => by
    obtain ⟨P, rfl⟩ := φ.rangeRestrict_surjective x
    induction P using MvPolynomial.induction_on with
    | C c => exact (φ.rangeRestrict.commutes c).symm ▸ isIntegral_algebraMap (x := algebraMap ℂ (Algebra.adjoin ℂ s) c)
    | add _ _ i i' => exact map_add φ.rangeRestrict _ _ ▸ i.add i'
    | mul_X _ o i =>
      rw [map_mul]
      refine i.mul ?_
      rcases o with o | o
      · exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : Algebra.adjoin ℂ s))
      · obtain ⟨P, m, z⟩ := exists_monic_relation_scaled_coordinates (hi o)
        refine ⟨P.map (aeval fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : _ →ₐ[ℂ] Algebra.adjoin ℂ s).toRingHom, m.map _, Subtype.ext ?_⟩
        rw [Polynomial.eval₂_map]
        refine (Polynomial.hom_eval₂ _ _ φ.range.val.toRingHom _).trans (Eq.trans ?_ z)
        congr 1
        · exact RingHom.ext fun Q => (congrArg Subtype.val (comp_aeval_apply _ (Algebra.adjoin ℂ s).val Q)).trans (ev .inl Q)
        · exact aeval_X _ _
  obtain ⟨J, blo_104⟩ := exists_independent_subfamily_span_eq h_loc_19442 it
  refine ⟨J, fun j P h z => algebraicIndependent_iff.1 blo_104 P ?_⟩
  exact Subtype.ext ((ev (.inl ∘ J) P).trans (funext fun y => (homogeneous_aeval_mul_variable Y 1 (fun y => a y ∘ J) h y).trans (by rw [z y y.2]; simp)))
theorem eval_weighted_homogeneous_scale [Fintype κ] {ι : Type} [Fintype ι] {d : ι → ℂ} {U T : ℝ} (threshold_subspace_1 : 0 ≤ U) (l : Fintype.card ι ≤ T) (h : ∀ o, BoundedAlgebraicInteger U (d o)) :
    BoundedAlgebraicInteger (T * U) (∏ o, d o) ∧ ∀ o, BoundedArithmeticTheta Y U k (fun y => d o * f y) a → BoundedArithmeticTheta Y (U + T * U) k (fun y => (∏ o, d o) * f y) a := by
  classical
  have p : ∀ s : Finset ι, BoundedAlgebraicInteger (T * U) (∏ o ∈ s, d o) := fun s => W.IntegralLinearIndependence.mono (W.IntegralLinearIndependence.witt_filtration_finset_prod s d _ fun o _ => h o) (by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.card_le_univ).trans l) threshold_subspace_1)
  refine ⟨p _, fun o u => ?_⟩
  simpa only [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ o)] using
    (W.PolynomialDifferentials_4.polynomial_differentiation_property _ _ κ _ _ _ _ 1 _ _ 0 one_pos u).2.2.2.1 _ (p (Finset.univ.erase o))

theorem exists_residue_specialization : differentiable_extension_condition_1 := fun exists_integral_commutator_expansion li n => by
  obtain ⟨c₁, li⟩ := li n
  choose c₂ partial_derivative_relations using rel
  obtain ⟨c, hc⟩ := indexed_polynomial_row.GeometricallyPrimeLinearPresentation.exists_pow_ge_polynomial ((1 + .X) * (4 * ((2 * .X ^ 2 + 2 * .X) ^ c₁ + .X + .X ^ (1 + n ^ 2 + 2 * n)) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e +
    (.X * (.X ^ (1 + n ^ 2 + 2 * n) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e + 2 * .X ^ 2))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun D r M w z Δ exi_145 h_arg_13333 E k k' m m' r' a b u S B constantZero_1 com_109 h_loc_20332 h_loc_20909 matrix_transform_bound_mono_1 fa fb valuation_int_eq_one_of_not_dvd_1 sp it ⟨I, ib⟩ exi_122 hS => ?_⟩
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, ch⟩ := ex exists_integral_commutator_expansion hβ
  have M0 := E.pos.2.1
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.differential_anticommutes_with_action D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans exi_145
  have cl := Finset.single_le_sum (f := c₂) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le en))
  have int_109 : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.differential_anticommutes_with_action D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left exi_145 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize ∑ e ∈ Finset.range (n + 1), c₂ e = c₃ at hc cl
  generalize 1 + n ^ 2 + 2 * n = g at hc int_109
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have complex_cross_ratio : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have h_mem_113 : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 complex_cross_ratio h_mem_113 ⊢
  have adjoint_relation_of_local_coordinates : 0 ≤ T := constantZero_1.trans h_mem_113
  have complex_phase_1 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have transfer_of_algebraic_independent_images : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have transform_polynomial_pair : ∀ l, D.OrthogonalTripotentDecomposition M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have h_loc_7470 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1).trans (int_109 _ transfer_of_algebraic_independent_images))).trans complex_phase_1
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.OrthogonalTripotentDecomposition M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, bounded_complex_family B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, BoundedAlgebraicInteger ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ exi_145 h_arg_13333 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨matrix_transform_bound_mono_1.1, fun j v => matrix_transform_bound_mono_1.2 j (by omega)⟩ transform_polynomial_pair valuation_int_eq_one_of_not_dvd_1 (fun j => ⟨e ▸ orthogonal_decomposition_pow (fa j) k₂, (sp _).1 (e ▸ orthogonal_decomposition_pow (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, frame_residual, n _ frame_residual⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.IntegralLinearIndependence.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.IntegralLinearIndependence.mono (mul_pow s _ _ ▸ W.IntegralLinearIndependence.pow (h.2 i) k₂) (mul_le_mul (by linarith) h_mem_113 constantZero_1 adjoint_relation_of_local_coordinates)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le transfer_of_algebraic_independent_images)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.IntegralLinearIndependence.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, analytic_at_of_local_condition, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb exi_122 fun y v => (hS y v).2.1
  obtain ⟨l', α, h_ne_zero_1027, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => exi_122 y v (funext fun j => (pow_eq_zero_iff'.1
    (eq_zero_of_int_and_vanishing (integrality_of_scaled_linear_expression (fun i => (it i).1) analytic_at_of_local_condition fun y v => eγ y v j) h_loc_20332 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, h_loc_24581⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) h_loc_20332
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, h_loc_24581]; field_simp
  have ia := fun i => int_smul_of_ne_zero (it i).1 (ρ := ρ) fun z => div_ne_zero h_ne_zero_1027 analytic_at_of_local_condition (by rw [← h_loc_24581, z, zero_pow h_loc_20332.ne'])
  have fa : ∀ i, D.OrthogonalTripotentDecomposition M k fun y => (ρ • a y) i := fun i => tripotent_decomposition_const_mul_1 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have mat_110 : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.OrthogonalTripotentDecomposition M (k' * k) f →
      (∀ j, D.OrthogonalTripotentDecomposition M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.differential_anticommutes_with_action D + 1) → _, compatible_level_coordinates D.X fun y => b y ∘ I) →
      (∀ i, BoundedAlgebraicInteger V (α i)) → (∀ j i, BoundedAlgebraicInteger V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ BoundedArithmeticTheta D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ com_109 h_loc_20332 h_loc_20909 admissible_weight_valuation_bound_1 fb it ib hα hγ eα eγ => by
    obtain ⟨d, h_loc_19278, h, h'⟩ := partial_derivative_relations _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.cont_diff_at_smul_fderiv_apply E M0 h_loc_20332 (by
      rintro (_ | o); exacts [admissible_weight_valuation_bound_1, (mul_one k').symm ▸ fb o]) matrix_transform_bound_mono_1 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, exists_unique_adic_variable_lift⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) com_109
      have q : ∀ x α, (∀ i, BoundedAlgebraicInteger V (α i)) → l * x = α ⬝ᵥ u y → BoundedAlgebraicInteger (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [exists_unique_adic_variable_lift, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact SeparatingLevelCoordinates.dot_singleton_coordinate h hs
      refine ⟨t, fun z => mul_ne_zero s0 analytic_at_of_local_condition (by rw [← exists_unique_adic_variable_lift, z, zero_pow com_109.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (matrix_transform_bound_mono_1.1 v)), SeparatingLevelCoordinates.coordinate_derivative_of_simple_root com_109 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (matrix_transform_bound_mono_1.1 v) o))])
      (int_109 _ (by nlinarith))) ib (integrality_of_scaled_linear_expression it analytic_at_of_local_condition eα)
    have h_loc_20909 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast h_loc_20909
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.differential_anticommutes_with_action D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, h_loc_19278, W.IntegralLinearIndependence.mono h le, bounded_arithmetic_theta_mono h' le⟩
  choose d n1 h2 h3 using fun i => mat_110 k k' m' _ b _ γ com_109 h_loc_20332 (by omega) (orthogonal_decomposition_pow (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have finite_of_separating_valuations : ∀ o, D.OrthogonalTripotentDecomposition M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, orthogonal_decomposition_pow (fb _) k]
  choose d' power_growth_estimate_of_le_pow h4 h5 using fun j => mat_110 k' k m _ (fun y => ρ • a y) _ α h_loc_20332 com_109 (by omega) (orthogonal_decomposition_pow (fb j) k) fa ia (algebraic_independent_of_adjoin_eq_top com_109 h_loc_20332 ⟨_, frame_residual⟩
    (fun j j' P P' p p' e => ch.det_pow_mul_prod_det_eq (homogeneous_eval_tripotent_decomposition finite_of_separating_valuations p).1.1 (homogeneous_eval_tripotent_decomposition finite_of_separating_valuations p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => integrality_of_scaled_linear_expression ia analytic_at_of_local_condition fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have threshold_subspace_1 : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have h_loc_20909 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @eval_weighted_homogeneous_scale _ κ D.X k a f _ _ _ (Sum.elim d d') _ T threshold_subspace_1 (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, power_growth_estimate_of_le_pow o]), W.IntegralLinearIndependence.mono (sc _ 0 b 0).1 (by linarith),
    fun i => bounded_arithmetic_theta_mono ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => bounded_arithmetic_theta_mono ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩

end finite_scale_index.polynomial_differential_condition_15.RationalSymplecticTransport
