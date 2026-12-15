import P.ExistsChartForParameterFiber_M76889
import P.AuxiliaryPolynomialBounds_M96979

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.PolynomialValuation_9
open MvPolynomial finite_scale_index.H.PolynomialValuations finite_scale_index.H.PolynomialSubfields finite_scale_index.IsHypersurfacePresentation SiegelGeometry.scalar_extension_condition_1
open finite_scale_index.N (EvenAutomorphicFunctionConditions GeneratedFunctionAlgebra)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {ζ : ℂ} {m l Y n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

def up (T : Fin 1 ⊕ Fin n → L) (E : ℕ) : Fin 1 ⊕ Fin n → L := Sum.elim (fun _ => T (.inl 0) ^ E) fun r => T (.inr r)
section
variable {T : Fin 1 ⊕ Fin n → L} {E : ℕ}
theorem germ_submodule_of_spanning (s) : up T E s ∈ mem_valuation_subring_of_over T := by
  rcases s with s | s
  exacts [pow_mem (generator_mem_1 T _) E, generator_mem_1 T _]
theorem map_mem_up_iff (inverse_matrix_relations : 0 < E) (s) : T s ∈ mem_valuation_subring_of_over (up T E) := by
  rcases s with s | s
  exacts [Subsingleton.elim 0 s ▸ mem_valuation_subring_of_pow_mem_1 inverse_matrix_relations (generator_mem_1 (up T E) (.inl 0)), generator_mem_1 (up T E) (.inr s)]
theorem alg_equiv_mem_valuation_subring_of_mem (inverse_matrix_relations : 0 < E) (g : L ≃ₐ[matrix_submodule (up T E)] L) (a : L) (h : a ∈ mem_valuation_subring_of_over T) : g a ∈ mem_valuation_subring_of_over T :=
  map_mem_valuation_subring_of_forall_mem (.id L) germ_submodule_of_spanning (map_mem_valuation_subring_of_fixing_family (g : L →+* L) (alg_equiv_fix_generator g) (map_mem_valuation_subring_of_forall_mem (.id L) (map_mem_up_iff inverse_matrix_relations) h))
theorem is_transcendence_basis_up (inverse_matrix_relations : 0 < E) (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis ℚ (up T E) := prime_condition_change_point hT fun s => mem_field_of_mem_valuation_set (map_mem_up_iff inverse_matrix_relations s)
theorem exists_alg_equiv_of_fixed_values (inverse_matrix_relations : 0 < E) (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] (φ : mem_valuation_subring_of_over T →+* F) (s : F →+* F)
    (h : ∀ r, s (val φ (up T E r)) = val φ (up T E r)) : ∃ g : L ≃ₐ[matrix_submodule (up T E)] L, ∀ b ∈ mem_valuation_subring_of_over T, s (val φ b) = val φ (g b) := by
  have := (is_transcendence_basis_up inverse_matrix_relations hT).isAlgebraic_field
  obtain ⟨g, hg⟩ := finite_scale_index.N.exists_action_relating_embeddings (alg_equiv_mem_valuation_subring_of_mem inverse_matrix_relations) φ (s.comp φ) fun b ⟨k, e⟩ => by
    obtain ⟨f, hf⟩ := (fraction_field_image_of_independent (is_transcendence_basis_up inverse_matrix_relations hT).1).mem_of_integral_over_adjoin (b := k) (e ▸ mem_iff_is_integral.1 (map_mem_valuation_subring_of_forall_mem (.id L) (map_mem_up_iff inverse_matrix_relations) b.2))
    rw [← val_eq_hom φ, ← val_eq_hom (s.comp φ), ← e, ← hf]
    exact (place_aeval φ germ_submodule_of_spanning f).trans (.trans (by simp only [val_comp, h]) (place_aeval _ germ_submodule_of_spanning f).symm)
  exact ⟨g, fun b hb => by rw [val_of_cross_mul φ hb, val_of_cross_mul φ (alg_equiv_mem_valuation_subring_of_mem inverse_matrix_relations g b hb)]; exact hg ⟨b, hb⟩⟩
end

structure RationalBoxApproximation (Λ : iterated_ratio_closure C ζ m l Y) (c₀ : Fin (C.r 3)) (p : complex_coordinate_condition D.n ℝ) (Ψ : Finset K) (t : Fin n → K) (N e M ν : ℕ) (a : K → ℕ)
    (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L) (u : Option (Fin (C.r 3)) → L) (V : Λ.A → L) : Prop where
  hm : valuation_approximation_condition_2
  hz : complex_valuation_condition C ζ
  hp : p ∈ D.X
  p0 : C.θ 3 p c₀ ≠ 0
  tow : weighted_tuple_condition Ψ N e a t
  bas : IsTranscendenceBasis ℚ T
  mon : ∀ r, i (t r) = T (.inl 0) ^ (e * Nat.card Λ.G * a (t r)) * T (.inr r)
  M0 : 0 < M
  e0 : 0 < e * Nat.card Λ.G
  ju : ∀ o, J (u o) = graded_coordinate_value C ζ c₀ p o ∧ (u o = 0 ∨ ∃ ψ ∈ Ψ, M * u o = i ψ)
  relation_coefficients : ∀ x, J (V x) = Λ.U c₀ p x ∧ ν * V x ∈ mem_valuation_subring_of_over T
variable {Λ : iterated_ratio_closure C ζ m l Y} {c₀ : Fin (C.r 3)} {p : complex_coordinate_condition D.n ℝ} {Ψ : Finset K} {t : Fin n → K} {N e M ν : ℕ} {a : K → ℕ}
  {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  (S : RationalBoxApproximation Λ c₀ p Ψ t N e M ν a i J T u V) {W : ValuationSubring L}
include S

theorem RationalBoxApproximation.arithmeticAction_1 (ι : L →+* L) (h : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ) : ∃ g, ∀ x, ι (V x) = Λ.exists_ring_maps_with_nilpotent_images g V x := by
  have v : ∀ y, val ((J.comp ι).comp (⊤ : Subring L).subtype) y = J (ι y) := fun y => val_of_cross_mul _ (Subring.mem_top y)
  refine (spec S.hm S.hz Λ S.hp S.p0 S.hp S.p0 J (fun o => (S.ju o).1) (fun x => (S.relation_coefficients x).1) _ (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) fun o => (v _).trans (.trans (congrArg J ?_) (S.ju o).1)).imp fun g e x =>
      J.injective (((v _).symm.trans (e x)).trans (S.relation_coefficients _).1.symm)
  obtain e | ⟨ψ, b, e⟩ := (S.ju o).2
  · rw [e, map_zero]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 S.M0.ne') (by rw [e, ← h ψ b, ← e, map_mul, map_natCast])
theorem RationalBoxApproximation.image_mem_valuation_subring (r) : i (t r) ∈ mem_valuation_subring_of_over T := S.mon r ▸ mul_mem (pow_mem (generator_mem_1 T _) _) (generator_mem_1 T _)
theorem RationalBoxApproximation.scaled_image_mem_valuation {ψ} (h : ψ ∈ Ψ) : N * i ψ ∈ mem_valuation_subring_of_over T := by simpa using map_mem_valuation_subring_of_forall_mem i S.image_mem_valuation_subring (S.tow.2.2.1 ψ h)
theorem RationalBoxApproximation.fixed_of_lift_fixed (ι : L ≃+* L) (h : ∀ s, ι (up T (e * Nat.card Λ.G) s) = up T (e * Nat.card Λ.G) s) (r) : ι (i (t r)) = i (t r) := by
  rw [S.mon, pow_mul, map_mul, map_pow]
  exact congrArg₂ (· ^ _ * ·) (h (.inl 0)) (h (.inr r))
theorem RationalBoxApproximation.automorphism_fixes_generators (ι : L ≃+* L) (h : ∀ r, ι (i (t r)) = i (t r)) (P : L → Prop) (mul : ∀ x ∈ mem_valuation_subring_of_over T, ∀ y ∈ mem_valuation_subring_of_over T, P x → P (x * y))
    (h1 : ∀ ψ ∈ Ψ, P (ι (N * i ψ) - N * i ψ)) (h2 : ∀ ψ ∈ Ψ, ¬ P (N * (N * i ψ))) : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ := by
  refine ((S.tow.2.2.2 L i).1 ι h).2.resolve_right fun ⟨ψ, b, ψ', b', c, d, e⟩ => h2 ψ' b' ?_
  have := mul _ (sub_mem (by simpa using map_mem_valuation_subring_of_forall_mem (ι.toRingHom.comp i) (fun r => (h r).symm ▸ S.image_mem_valuation_subring r) (S.tow.2.2.1 ψ b)) (S.scaled_image_mem_valuation b)) _
    (map_mem_valuation_subring_of_forall_mem i S.image_mem_valuation_subring d) (h1 ψ b)
  rwa [map_mul, map_natCast, ← mul_sub, mul_assoc, e] at this

theorem RationalBoxApproximation.derivation_of_leibniz_1 (valuation_small_coordinate_estimate : finite_scale_index.N.valuation_extension_condition_16) (hψ : ∀ O, EvenAutomorphicFunctionConditions (eval_int_mv_polynomial T) W O → ∀ ψ ∈ Ψ, ∃ k, O.valuation (i ψ) = O.valuation (T (.inl 0)) ^ k) {NF : ℕ}
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ p (a, ω) - Λ.U c₀ p (a, ω')) < 1) → ω = ω')
    (un : W.valuation ((N * M * ν * NF : ℕ) : L) = 1) (x) : mem_and_fixed_by_compatible_automorphisms T W (ν * V x) := fun O exists_rational_intertwiner_of_weight_vanishing => by
  classical
  obtain ⟨π, hπ, o⟩ := exists_rational_intertwiner_of_weight_vanishing.1
  have h_iff_61 : ∀ b ∈ mem_valuation_subring_of_over T, b ∈ O := fun b h => (is_integral_adjoin_iff_monic_eval_eq_zero _).1 (mem_iff_is_integral.1 h) O fun f => (o f).1
  have le := fun b h => (O.valuation_le_one_iff b).2 (h_iff_61 b h)
  refine ⟨h_iff_61 _ (S.relation_coefficients x).2, fun g hg => ?_⟩
  rw [map_mul, map_natCast]
  refine congrArg _ ?_
  obtain h | h := (le _ (generator_mem_1 T (.inl 0))).eq_or_lt
  swap
  · obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106, -, scaled_product_le_scaled_sq⟩ := valuation_small_coordinate_estimate _ L T S.bas (.inl 0) _ O {V x} g S.e0 (o.indep_pair_reassoc hπ X_prime
      (hπ.associated_of_dvd X_prime ((o _).2.1 (by simpa using h))).symm.dvd) (alg_equiv_fix_generator g) fun b h => hg b (mem_iff_is_integral.1 h)
    obtain ⟨γ, hγ⟩ := S.arithmeticAction_1 (κ ^ e).toRingHom ((S.tow.2.2.2 L i).1 κ (S.fixed_of_lift_fixed κ (Sum.forall.2 ⟨fun _ => shifted_commutator_sandwich_eq_zero, fun _ => mul_106 _ nofun⟩))).1
    have : ∀ k x, ((κ ^ e) ^ k) (V x) = Λ.exists_ring_maps_with_nilpotent_images (γ ^ k) V x := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => by rw [pow_succ, pow_succ]; exact (congrArg ((κ ^ e) ^ k) (hγ x)).trans (ih _)
    exact (scaled_product_le_scaled_sq _ (Finset.mem_singleton_self _)).trans (by rw [pow_mul, this, pow_card_eq_one']; rfl)
  have u1 : O.valuation ((N * M * ν * NF : ℕ) : L) = 1 := (le _ (natCast_mem _ _)).eq_or_lt.resolve_right fun l =>
    (exists_rational_intertwiner_of_weight_vanishing.2 _ (mem_iff_is_integral.1 (natCast_mem _ _)) l).ne un
  have hlo_163 := is_unit_of_common_dvd (a := N) ⟨M * ν * NF, by ring⟩ u1
  have unit_evaluation_coordinate_estimate : ∀ ψ ∈ Ψ, O.valuation (i ψ) = 1 := fun ψ b => (hψ O exists_rational_intertwiner_of_weight_vanishing ψ b).elim fun k e => by rw [e, h, one_pow]
  obtain ⟨γ, hγ⟩ := S.arithmeticAction_1 g (S.automorphism_fixes_generators g (fun r => by rw [S.mon]; simp [alg_equiv_fix_generator]) (O.valuation · < 1)
    (fun x _ y b c => by rw [mul_comm, map_mul]; exact finite_scale_index.N.mul_lt_one_of_le_of_lt_3 (le y b) c) (fun ψ b => hg _ (mem_iff_is_integral.1 (S.scaled_image_mem_valuation b)))
    fun ψ b => by simp [hlo_163, unit_evaluation_coordinate_estimate ψ b])
  obtain ⟨O', hO⟩ := prime_quotient_substitution_relations (J.comp O.subtype) (J.injective.comp Subtype.val_injective) O.subtype O fun x => x.2
  have one : ∀ y, O.valuation y = 1 → O'.valuation (J y) = 1 := fun y e => by
    have := hO ⟨y, (O.valuation_le_one_iff _).1 e.le⟩
    exact ((O'.valuation_le_one_iff _).2 this.1).eq_or_lt.resolve_right fun l => (this.2.1 l).ne e
  have eva_110 : ∀ c, exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p c ≠ 0 → O'.valuation (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p c) = 1 := fun c ne => by
    obtain ⟨e, z | ⟨ψ, b, z⟩⟩ := S.ju (some c)
    · exact (ne (e.symm.trans (by rw [z, map_zero]))).elim
    refine (congrArg _ e.symm).trans (one _ ?_)
    rw [← unit_evaluation_coordinate_estimate ψ b, ← z, map_mul, is_unit_of_common_dvd (a := M) ⟨N * ν * NF, by ring⟩ u1, one_mul]
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (polynomial_sum_range_bound C).model.exists_bounded_eliminant_of_invariant_family p S.hp
  refine (hγ x).trans (congrArg (fun ω => V (x.1, ω)) (fr O' (map_natCast J NF ▸ one _ (is_unit_of_common_dvd (dvd_mul_left _ _) u1)) (fun c => ?_)
    ⟨Q, bracket_quadratic_form_le, ?_⟩ _ _ fun b => ?_))
  · exact (eq_or_ne (exists_intermediate_field_with_indep_generators (C.θ 3) c₀ p c) 0).elim (fun e => e ▸ zero_mem _) fun e => (O'.valuation_le_one_iff _).1 (eva_110 c e).le
  · rw [map_prod]
    exact Finset.prod_eq_one fun c h => eva_110 c (div_ne_zero (Finset.prod_ne_zero_iff.1 definable_formula_exists_arrays c h) S.p0)
  have := hg _ (mem_iff_is_integral.1 (S.relation_coefficients (b, x.2)).2)
  rw [map_mul, map_natCast, ← mul_sub, map_mul, is_unit_of_common_dvd (a := ν) ⟨N * M * NF, by ring⟩ u1, one_mul] at this
  have := (hO ⟨_, (O.valuation_le_one_iff _).1 this.le⟩).2.2 this
  rw [← (S.relation_coefficients _).1, ← (S.relation_coefficients _).1, ← map_sub]
  exact (congrArg (fun y => O'.valuation (J (y - V (b, x.2)))) (hγ (b, x.2))).symm.trans_lt this

def RationalBoxApproximation.H (W : ValuationSubring L) : Subgroup ((L ≃ₐ[matrix_submodule (up T (e * Nat.card Λ.G))] L) × Λ.G) where
  carrier := {z | (∀ b ∈ mem_valuation_subring_of_over T, W.valuation (z.1 b - b) < 1) ∧ ∀ x, z.1 (V x) = Λ.exists_ring_maps_with_nilpotent_images z.2 V x}
  one_mem' := ⟨by simp, fun _ => rfl⟩
  mul_mem' := fun {y z} ⟨a, b⟩ ⟨c, d⟩ => ⟨fun x h => by
    simpa using W.valuation.map_add_lt (a _ (alg_equiv_mem_valuation_subring_of_mem S.e0 z.1 x h)) (c x h), fun x => (congrArg y.1 (d x)).trans (b _)⟩
  inv_mem' := fun {z} ⟨a, b⟩ => ⟨fun x h => by
    rw [W.valuation.map_sub_swap]; simpa using a _ (alg_equiv_mem_valuation_subring_of_mem S.e0 z.1⁻¹ x h), fun x => z.1.symm_apply_eq.2 (by
      simpa [iterated_ratio_closure.exists_ring_maps_with_nilpotent_images] using (b (x.1, z.2.1⁻¹ x.2)).symm)⟩
theorem RationalBoxApproximation.exi_112 (g : L ≃ₐ[matrix_submodule (up T (e * Nat.card Λ.G))] L) : (g (T (.inl 0)) / T (.inl 0)) ^ (e * Nat.card Λ.G) = 1 := by
  rw [div_pow, ← map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.bas.1.ne_zero _))).2 (alg_equiv_fix_generator g (.inl 0))
theorem RationalBoxApproximation.exists_unique_controlled_labelling (pu : arithmetic_valuation_condition_7) (hT : ∀ s, T s ∈ W) (un : ∀ x, mem_and_fixed_by_compatible_automorphisms T W (ν * V x)) (successor_subspace : W.valuation ((e * Nat.card Λ.G : ℕ) : L) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_int_mv_polynomial T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ ¬ W.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ : ℤ) : L) < 1)
    {y z} (hy : y ∈ S.H W) (hz : z ∈ S.H W) {k s : ℕ}
    (h : W.valuation ((y.1 (T (.inl 0)) / T (.inl 0)) ^ k - (z.1 (T (.inl 0)) / T (.inl 0)) ^ s) < 1) : y.2 ^ k = z.2 ^ s := by
  have definable_coordinate_bounds : ∀ {x x' : L}, x ^ (e * Nat.card Λ.G) = 1 → x' ^ (e * Nat.card Λ.G) = 1 → W.valuation (x - x') < 1 → x = x' := fun a b c => by
    have r1 := SiegelGeometry.ArithmeticMatrixTheory.valuation_root_of_unity_2 W.valuation S.e0.ne' b
    have tendsto_inv_pow_at_top_zero := W.valuation.ne_zero_iff.1 (r1.trans_ne one_ne_zero)
    exact (div_eq_one_iff_eq tendsto_inv_pow_at_top_zero).1 (SiegelGeometry.ArithmeticMatrixTheory.root_of_unity_eq_one W.valuation successor_subspace (by rw [div_pow, a, b, div_one])
      (by rwa [div_sub_one tendsto_inv_pow_at_top_zero, map_div₀, r1, div_one]))
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ z ∈ S.H W, ∀ k : ℕ, (z.1 ^ k) (T (.inl 0)) = (z.1 (T (.inl 0)) / T (.inl 0)) ^ k * T (.inl 0) := fun z hz k => by
    have f := definable_coordinate_bounds (by rw [← map_pow, S.exi_112, map_one]) (S.exi_112 z.1) (hz.1 _ (mem_valuation_subring_of_pow_mem_1 S.e0 (S.exi_112 z.1 ▸ one_mem _)))
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, pow_succ, mul_assoc, div_mul_cancel₀ _ (S.bas.1.ne_zero _)]
  obtain ⟨d1, d2⟩ := mul_mem (inv_mem (pow_mem hz s)) (pow_mem hy k)
  obtain ⟨g, hg⟩ := SiegelGeometry.weighted_degree_sequence_condition.Int_100.exists_action_comp_embedding S.bas (.id L) (((z ^ s)⁻¹ * y ^ k).1 : L →+* L) (Sum.forall.2 ⟨fun r =>
    Subsingleton.elim 0 r ▸ (z.1 ^ s).symm_apply_eq.2 ((exists_uniform_valuation_bound_of_is_algebraic y hy k).trans (.trans (congrArg (· * _) (definable_coordinate_bounds
      (by rw [pow_right_comm, S.exi_112, one_pow]) (by rw [pow_right_comm, S.exi_112, one_pow]) h)) (exists_uniform_valuation_bound_of_is_algebraic z hz s).symm)), fun r =>
      alg_equiv_fix_generator (T := up T _) _ (.inr r)⟩)
  refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun ω => observable_fiber_injective Λ S.hp S.p0 fun b => ?_))).symm
  rw [← (S.relation_coefficients _).1, ← (S.relation_coefficients _).1]
  refine congrArg J (by_contra fun ne => ?_)
  obtain ⟨Q, μ, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := top _ _ ne
  refine eva_104 (pu _ L T S.bas W g _ Q μ hT (fun b h => (congrArg (fun y => W.valuation (y - b)) (hg b)).trans_lt (d1 b (mem_iff_is_integral.2 h)))
    (un (b, ω)) (.trans (congrArg (Q.eval₂ (eval_int_mv_polynomial T)) ?_) bracket_quadratic_form_le) definable_formula_exists_arrays)
  rw [map_mul, map_natCast, ← mul_sub]
  exact congrArg (fun y => (ν : L) * (y - V (b, ω))) ((hg _).trans (d2 (b, ω)))

end finite_scale_index.H.PolynomialValuation_9
