module
public import P.MapAevalAeval_M45931

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Polynomial prime_poly_ring
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K p]

theorem teichmuller_polynomial_vanishes {G : (prime_poly_ring p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (polynomial_condition_of_prime_lift G) = 0)
    (h1 : aevalAeval x y (derivative (polynomial_condition_of_prime_lift G)) ≠ 0) :
    ∃ z : prime_poly_ring p K, prime_polynomial_eval z = y ∧ (map_bivariate_prime_poly (algebraMap k K) G).evalEval (witt_weight_bound_teichmuller x) z = 0 := by
  have hg : aevalAeval x y (derivative (polynomial_condition_of_prime_lift G)) ^ p ≠ 0 := pow_ne_zero _ h1
  refine ⟨twist_by_torsion y (-aevalAeval x y (reduce_bivariate G) / aevalAeval x y (derivative (polynomial_condition_of_prime_lift G)) ^ p),
    prime_polynomial_eval_pair _ _, prime_residue_joint_injective ?_ ?_⟩
  · rw [prime_eval_eval_eval, prime_eval_teichmuller, prime_polynomial_eval_pair, h0, map_zero]
  · rw [residue_polynomial_eval_1, prime_polynomial_eval_pair, residue_polynomial_value_pair, residue_value_zero, mul_div_cancel₀ _ hg, add_neg_cancel]

theorem local_reduction_polynomial_relation {G : (prime_poly_ring p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (polynomial_condition_of_prime_lift G) = 0)
    (h1 : aevalAeval x y (derivative (polynomial_condition_of_prime_lift G)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (prime_poly_ring p k) A) (M : LocalReductionData p k K A) (z : A),
      M.exists_valuation_adapted_coordinates = x ∧ M.red z = y ∧ aevalAeval M.coord z G = 0 := by
  obtain ⟨z, h_loc_8439, hz⟩ := teichmuller_polynomial_vanishes h0 h1
  let I : Ideal (prime_poly_ring p k)[X][Y] := Ideal.span {G}
  have h_mem_1697 : G ∈ I := Ideal.subset_span rfl
  let exists_germ_action_hom : (prime_poly_ring p k)[X][Y] →+* K :=
    (aevalAeval x y : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom prime_polynomial_eval))
  have h_loc_2539 : ∀ Q, exists_germ_action_hom Q = aevalAeval x y (polynomial_condition_of_prime_lift Q) := fun _ => rfl
  let orthogonal_projection_compatibility : (prime_poly_ring p k)[X][Y] ⧸ I →+* K := Ideal.Quotient.lift I exists_germ_action_hom fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, h_loc_2539 G, h0, mul_zero]
  let J := RingHom.ker orthogonal_projection_compatibility
  have : J.IsPrime := RingHom.ker_isPrime orthogonal_projection_compatibility
  have blo_104 : ∀ s : J.primeCompl, orthogonal_projection_compatibility s ≠ 0 := fun s => s.2
  let A := Localization.AtPrime J
  let red : A →+* K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := orthogonal_projection_compatibility)
    fun s => isUnit_iff_ne_zero.mpr (blo_104 s)
  have h_loc_10644 : ∀ Q, red (algebraMap _ A (Ideal.Quotient.mk I Q)) = aevalAeval x y (polynomial_condition_of_prime_lift Q) := fun Q => by
    simp only [red, IsLocalization.lift_eq, orthogonal_projection_compatibility, Ideal.Quotient.lift_mk, h_loc_2539]
  let f : (prime_poly_ring p k)[X][Y] →ₐ[prime_poly_ring p k] A :=
    (IsScalarTower.toAlgHom (prime_poly_ring p k) ((prime_poly_ring p k)[X][Y] ⧸ I) A).comp (Ideal.Quotient.mkₐ _ I)
  have h_mem_1557 : ∀ Q, f Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun _ => rfl
  have hf : ∀ Q, aevalAeval (f (C X)) (f X) Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun Q =>
    congrArg (fun g => g Q) ((aevalAevalEquiv (prime_poly_ring p k) A).apply_symm_apply f)
  have hG : aevalAeval (f (C X)) (f X) G = 0 := by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr h_mem_1697, map_zero]
  let h_loc_9916 : (prime_poly_ring p k)[X][Y] →+* prime_poly_ring p K :=
    (evalEvalRingHom (witt_weight_bound_teichmuller x) z).comp (mapRingHom (mapRingHom (map_cell_measure (algebraMap k K))))
  have h_loc_16527 : ∀ Q, h_loc_9916 Q = (map_bivariate_prime_poly (algebraMap k K) Q).evalEval (witt_weight_bound_teichmuller x) z := fun _ => rfl
  let base_change_morphism : (prime_poly_ring p k)[X][Y] ⧸ I →+* prime_poly_ring p K := Ideal.Quotient.lift I h_loc_9916 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, h_loc_16527 G, hz, mul_zero]
  have hc0 : ∀ a, prime_polynomial_eval (base_change_morphism a) = orthogonal_projection_compatibility a := fun a => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [base_change_morphism, orthogonal_projection_compatibility, Ideal.Quotient.lift_mk, h_loc_16527, h_loc_2539, prime_eval_eval_eval, prime_eval_teichmuller, h_loc_8439]
  let hom : A →+* prime_poly_ring p K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := base_change_morphism)
    fun s => is_unit_iff_finite_place_eq_one.mpr (by rw [hc0]; exact isUnit_iff_ne_zero.mpr (blo_104 s))
  have halg : ∀ l : prime_poly_ring p k,
      algebraMap (prime_poly_ring p k) A l = algebraMap _ A (Ideal.Quotient.mk I (C (C l))) := fun l => by
    rw [IsScalarTower.algebraMap_apply (prime_poly_ring p k) ((prime_poly_ring p k)[X][Y] ⧸ I) A]
    rfl
  refine ⟨A, inferInstance, inferInstance,
    { red := red
      coord := f (C X)
      residue_expansion_of_constant := fun l => by rw [halg, h_loc_10644]; simp [polynomial_condition_of_prime_lift]
      is_unit_of_red_ne_zero := fun u hu => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
        rw [IsLocalization.AtPrime.isUnit_mk'_iff]
        intro ha
        apply hu
        have hs := congrArg red (IsLocalization.mk'_spec A a s)
        simp only [map_mul, red, IsLocalization.lift_eq] at hs
        rw [RingHom.mem_ker.mp ha] at hs
        exact (mul_eq_zero.mp hs).resolve_right (blo_104 s)
      vanish_of_coord_eq_zero := fun D hD hne_103 => hD.residue_derivation_of_generators hne_103 hG
        (by rw [hf, h_loc_10644, prime_lift_derivative]; exact h1) fun u => by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
          obtain ⟨h_arg_7977, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨Qs, hQs⟩ := Ideal.Quotient.mk_surjective (s : (prime_poly_ring p k)[X][Y] ⧸ I)
          refine ⟨h_arg_7977, Qs, ?_, ?_⟩
          · rw [hf, h_loc_10644, ← h_loc_2539]
            simpa only [← hQs, orthogonal_projection_compatibility, Ideal.Quotient.lift_mk] using blo_104 s
          · rw [hf, hf, hQs]
            exact IsLocalization.mk'_spec A _ s
      reduction_data_nonempty := ⟨
        { hom := hom
          reduce_hom := fun u => by
            refine RingHom.congr_fun (IsLocalization.ringHom_ext J.primeCompl (S := A)
              (j := prime_polynomial_eval.comp hom) (k := red) ?_) u
            refine RingHom.ext fun a => ?_
            simp only [RingHom.comp_apply, hom, red, IsLocalization.lift_eq, hc0]
          hom_algebra_map := fun l => by
            rw [halg]
            simp only [hom, IsLocalization.lift_eq, base_change_morphism, Ideal.Quotient.lift_mk, h_loc_16527]
            simp [map_bivariate_prime_poly] }⟩ },
    f X, ?_, ?_, hG⟩
  · show red (f (C X)) = x
    rw [h_mem_1557, h_loc_10644]
    simp [polynomial_condition_of_prime_lift]
  · show red (f X) = y
    rw [h_mem_1557, h_loc_10644]
    simp [polynomial_condition_of_prime_lift]

end w_arith.scalar_extension_condition_1
