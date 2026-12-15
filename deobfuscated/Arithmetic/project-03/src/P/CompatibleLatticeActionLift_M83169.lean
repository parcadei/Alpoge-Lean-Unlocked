import P.GaloisEquivariantOrbitData_M98976
import P.TenVariableDegreeInduction_M89297
import P.ExistsBihomogeneousCoordinates_M66894
import P.MemGeometricRelationIdealIff_M64859
import P.EquivariantAdditionCriterion_M74768
import P.ExistsEquivariantFrameLift_M14847
import P.ConjugateRelationIffSubMemLattice_M06991
import P.ExistsIterateStablePrimeSubset_M85684
import P.ExistsAutomorphismBetweenEmbeddings_M58204

set_option linter.unusedSectionVars false
namespace finite_place_sum.MatrixParameterBounds

open MvPolynomial int_106 PairedCoreHypotheses is_dependent_over_set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {e : Alg_100 →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : Equ_100}

theorem galois_orbit_conjugate_coordinates (h : Gal_100 e Λ f) {g : RingAut Alg_100} {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, conjugate_coordinate_relation f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', conjugate_coordinate_relation f σ z w ∧ conjugate_coordinate_relation f σ z' w' ∧ conjugate_coordinate_relation f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, quotient_action_compatible f σ φ := by
  have ex : ∀ z, ∃ w, conjugate_coordinate_relation f σ z w := fun z => h.ofl_100 (fun n => scalar_ne_zero_of_conjugate_eq_smul h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have exists_alg_equiv_of_fixed_values : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.exists_linear_map_of_period_uniformization (WeightedHomogeneity.continuous_at_gram_of_coordinates (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← exists_alg_equiv_of_fixed_values, hc, eval2_smul_of_is_homogeneous_1 e hp, k, mul_zero, map_zero])
      rw [exists_alg_equiv_of_fixed_values, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, conjugate_coordinate_relation f σ (z 0) (w 0) → conjugate_coordinate_relation f σ (z 1) (w 1) →
      conjugate_coordinate_relation (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine exists_quotient_map_of_galois_orbit h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, wed_100⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := conjugate_coordinates_under_transform (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (con_102 h wed_100).2
    ((con_102 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) wed_100 b)).1 k 0 trivial)

theorem compatible_lattice_action_lift (h : Gal_100 e Λ f) {Q : Type} [AddCommGroup Q] {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (exists_theta_mem_mul_with_smul_identity : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : compatible_group_actions K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : compatible_group_actions K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      conjugate_coordinate_relation f σ (r a) (r a')) :
    ∃ (A : Abe_100 K) (c u : _) (π : Q ⧸ L →+ TranslatedThresholdFamily A), AbelianUniformization e A c Λ f u ∧
      (∀ a : Q, WittCoordinateLift.map A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.exists_equivariant_frame_lift K fun σ s => by
    obtain ⟨g₀, h₀⟩ := ComplexArithmetic.exists_automorphism_between_embeddings_1 e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : compatible_group_actions K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine galois_orbit_conjugate_coordinates h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := exists_theta_mem_mul_with_smul_identity w n n0 m
      obtain ⟨b', rfl⟩ := exists_theta_mem_mul_with_smul_identity w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.exists_iterate_stable_prime_subset (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ TranslatedThresholdFamily A := .mk' j fun a b => tensor_map_left_injective A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have eventually_eq_of_equal_invariants : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (tensor_map_left_injective A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (eventually_eq_of_equal_invariants a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y => tensor_map_left_injective A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((eventually_eq_of_equal_invariants a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (WittCoordinateLift.map A e rfl P)
    obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, tensor_map_left_injective A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := ComplexArithmetic.formally_etale_derivation_extension e g.1
    rw [← q]
    exact (hj a').trans ((k.exists_independent_descent s (hj a) _).2 (co g σ s a a' q.symm)).symm

end finite_place_sum.MatrixParameterBounds
