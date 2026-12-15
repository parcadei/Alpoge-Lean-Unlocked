import P.BihomogeneousAtlasHypotheses_M32477

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.D.lie_trace_nondegeneracy
variable {s N n d a b : ℕ} {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
theorem matrix_coordinate_polynomial_of_nondegenerate {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : relation_monomials s N d → A) : map f (sum_relation_monomials x) = sum_relation_monomials fun α => f (x α) := by
  simp only [sum_relation_monomials, map_sum, map_monomial]
theorem aeval_option_map_of_fixed {ι : Type} (f : K →+* Ω) (y : ι → K) (P : MvPolynomial ι ℚ) : aeval (fun i => f (y i)) P = f (aeval y P) := (comp_aeval_apply y f.toRatAlgHom P).symm
attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials

theorem exists_common_exceptional_integer (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (gg : cone_transform_of_field_points) (x : relation_monomials s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (valuation_eq_uniformizer_pow_2 : ¬ cone_transform_condition n d a b (sum_relation_monomials x)) :
    ∃ u : MvPolynomial (relation_monomials s N d) ℚ, aeval x u ≠ 0 ∧ ∀ y : relation_monomials s N d → Ω, WeightFiltrationSplitting x y → aeval y u ≠ 0 → ¬ cone_transform_condition n d a b (sum_relation_monomials y) := by
  let f : MvPolynomial (relation_monomials s N d) ℚ →+* K := (aeval x : MvPolynomial (relation_monomials s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := gg s N n d a b (MvPolynomial (relation_monomials s N d) ℚ ⧸ RingHom.ker f) K (sum_relation_monomials fun α => Ideal.Quotient.mk _ (X α))
    ((exists_subst_hom_preserving_constant s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun y h ne p => valuation_eq_uniformizer_pow_2 ?_⟩
  have r := hu Ω (Ideal.Quotient.lift _ (aeval y : MvPolynomial (relation_monomials s N d) ℚ →ₐ[ℚ] Ω).toRingHom fun P m => h P m) ne (by
    rw [matrix_coordinate_polynomial_of_nondegenerate]
    exact (congrArg (fun t => cone_transform_condition n d a b (sum_relation_monomials t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [matrix_coordinate_polynomial_of_nondegenerate] at r
  exact (congrArg (fun t => cone_transform_condition n d a b (sum_relation_monomials t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem exists_quartic_duplication_matrix [IsAlgClosed Ω] (o : BihomogeneousAtlasHypotheses) (loc : polynomial_tuple_of_value_compatibility) (mem_of_iterate_smul_relation : absolute_value_field_hypothesis) (act : polynomial_encoding_of_scaled_matrix_action) (fib : matrix_orbit_membership_specialization) (a0 : 0 < a) (local_congruence_of_intertwining : valuation_index_relation a b) (f : K →+* Ω) (T : Finset K)
    (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ c : Finset (matrix_coordinate_polynomial s N Ω), ∀ F : matrix_coordinate_polynomial s N K, matrix_polynomial_grid_condition n d a b T F → ∃ h : GL (Fin N) Ω, matrix_action_on_polynomial h.val (map f F) ∈ c := by
  classical
  obtain ⟨t, ψ, A, ia, hA⟩ := act s N (N - (n + 1)) d
  obtain ⟨q, q0, full⟩ := o.field_valuation_condition_17 s N d
  obtain ⟨c, hc⟩ := mem_of_iterate_smul_relation _ _ K t A ψ _ (insert (q : K)⁻¹ T) ia fg (matrix_coordinate_polynomial s N Ω) (fun y => cone_transform_condition n d a b (sum_relation_monomials y))
    (fun y z => ∃ h : GL (Fin N) Ω, matrix_action_on_polynomial h.val (sum_relation_monomials fun α => f (y α)) = z) fun E _ _ x top => (em (cone_transform_condition n d a b (sum_relation_monomials x))).symm.imp (exists_common_exceptional_integer o.matrix_action_on_polynomial o.field_ring_condition_4 x top) fun exists_iterate_stable_prime_subset => by
      obtain ⟨p, τ, g, normalized_coordinate_ratio, low⟩ := local_congruence_of_intertwining s N n d t E x ψ top exists_iterate_stable_prime_subset fun O => ((hA E x).1 O).1
      refine ⟨p, τ, loc E _ t p x ψ τ top normalized_coordinate_ratio, fun u₀ w hw => (fib s N d p E x τ g u₀ w top hw low).imp fun u hu => ⟨hu.1, fun v => ?_⟩⟩
      refine (hu.2 Ω fun i => f (v i)).imp fun c hc y sp ne _ wed_100 => ?_
      obtain ⟨h, m⟩ := hc (fun α => f (y α)) (fun P z => by rw [aeval_option_map_of_fixed, sp P z, map_zero]) (by rw [aeval_option_map_of_fixed]; exact (map_ne_zero f).2 ne) fun i => by rw [aeval_option_map_of_fixed, aeval_option_map_of_fixed, wed_100, map_div₀]
      exact ⟨_, m, h, rfl⟩
  refine ⟨c, fun F ⟨exists_iterate_stable_prime_subset, transform_polynomial_pair⟩ => ?_⟩
  have ge : ∀ (u : Kˣ) (g : GL (Fin N) K), cone_transform_condition n d a b (C (u : K) * matrix_action_on_polynomial g.val F) := fun u g =>
    (((o.finite_field_condition_2 s N n d a b K _).1 (((o.finite_field_condition_2 s N n d a b K F).1 exists_iterate_stable_prime_subset).1 g).1).2.1 u).1
  have mv : ∀ (u v : K) g h, C v * matrix_action_on_polynomial h (C u * matrix_action_on_polynomial g F) = C (v * u) * matrix_action_on_polynomial (g * h) F := fun u v g h => by
    rw [(o.matrix_action_on_polynomial s N K _).2.2.1, (o.matrix_action_on_polynomial s N K F).2.1, map_mul, mul_assoc]
  obtain ⟨y, ⟨u, g, e⟩, z, m, h, rfl⟩ := hc {y | ∃ (u : Kˣ) (g : GL (Fin N) K), sum_relation_monomials y = C (u : K) * matrix_action_on_polynomial g.val F} ⟨fun y ⟨u, g, e⟩ => ⟨fun γ ⟨⟨G, g1, _⟩, V, v1, _⟩ => by
      have v0 : γ (.inr (0, 0)) ≠ 0 := left_ne_zero_of_mul_eq_one (((Matrix.mul_apply.trans (Fin.sum_univ_one _)).symm.trans (congrFun (congrFun v1 0) 0)).trans (Matrix.one_apply_eq 0))
      obtain ⟨w, hw⟩ := (IsUnit.of_mul_eq_one _ g1).map (Rat.castHom K).mapMatrix
      refine ⟨Units.mk0 _ (Rat.cast_ne_zero.2 v0) * u, g * w, ((hA K y).2 _).trans ?_⟩
      rw [e, mv, Units.val_mul g, hw]
      rfl, fun y' ⟨u', g', e'⟩ => ⟨Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => (u' * u⁻¹ : Kˣ), funext fun α => by
      have w : sum_relation_monomials (eventually_analytic_orbit_relation A (Sum.elim (fun i => (g⁻¹ * g').val i.1 i.2) fun _ => ((u' * u⁻¹ : Kˣ) : K)) y) = C ((u' * u⁻¹ : Kˣ) : K) * matrix_action_on_polynomial (g⁻¹ * g').val (sum_relation_monomials y) := (hA K y).2 _
      rw [e, mv, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right, mul_inv_cancel_left, ← e'] at w
      exact (((o.matrix_action_on_polynomial s N K F).2.2.2.2.1 d _).2 α).symm.trans ((congrArg (fun G : matrix_coordinate_polynomial s N K => G.coeff α.1) w.symm).trans (((o.matrix_action_on_polynomial s N K F).2.2.2.2.1 d _).2 α))⟩⟩, fun O hO => by
      obtain ⟨u, g, w⟩ := transform_polynomial_pair O fun t m => hO t (Finset.mem_insert_of_mem m)
      have e := ((o.matrix_action_on_polynomial s N K _).2.2.2.1 d (ge u g).multiadditive_extension).2.2.2
      have v := (O.valuation_le_one_iff _).2 (hO _ (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 q0.ne'))] at v
      refine ⟨_, ⟨u, g, e⟩, ((hA K _).1 O).2 ?_⟩
      rw [e]
      exact full n a b K O _ a0 (le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) v) (ge u g) w⟩ fun y ⟨u, g, e⟩ => (congrArg (cone_transform_condition n d a b) e).mpr (ge u g)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f u) (mul_pos s.succ_pos exists_iterate_stable_prime_subset.pos)
  have tendsto_inv_pow_at_top_zero : r ≠ 0 := fun z => (map_ne_zero f).2 u.ne_zero (by rw [← hr, z, zero_pow (mul_pos s.succ_pos exists_iterate_stable_prime_subset.pos).ne'])
  obtain ⟨w, hw⟩ : IsUnit (r • g.val.map f) := by
    rw [Algebra.smul_def]
    exact (tendsto_inv_pow_at_top_zero.isUnit.map _).mul (g.isUnit.map f.mapMatrix)
  have k := (o.matrix_action_on_polynomial s N K F).2.2.2.2.2.1 Ω f
  refine ⟨w * h, ?_⟩
  rwa [Units.val_mul, ← (o.matrix_action_on_polynomial s N Ω _).2.1, hw, ((o.matrix_action_on_polynomial s N Ω _).2.2.2.1 d (k.2.2.2.2 d exists_iterate_stable_prime_subset.multiadditive_extension)).2.1, hr, ← k.1, ← map_C f, ← map_mul, ← e, matrix_coordinate_polynomial_of_nondegenerate]
end ProjectiveVarieties_1.D.lie_trace_nondegeneracy

theorem ProjectiveVarieties_1.D.finite_intermediate_field_of_polynomial : ProjectiveVarieties_1.D.BihomogeneousAtlasHypotheses → ProjectiveVarieties_1.D.polynomial_tuple_of_value_compatibility → ProjectiveVarieties_1.D.absolute_value_field_hypothesis → ProjectiveVarieties_1.D.polynomial_encoding_of_scaled_matrix_action → ProjectiveVarieties_1.D.matrix_orbit_membership_specialization → ProjectiveVarieties_1.D.finite_geometric_orbit_representatives :=
  fun o loc mem_of_iterate_smul_relation act fib _ _ a0 local_congruence_of_intertwining _ _ _ _ K _ _ T fg => ProjectiveVarieties_1.D.lie_trace_nondegeneracy.exists_quartic_duplication_matrix o loc mem_of_iterate_smul_relation act fib a0 local_congruence_of_intertwining (algebraMap K (AlgebraicClosure K)) T fg
