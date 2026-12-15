import P.ExistsUniformLatticeBound_M87436
noncomputable section
namespace w_arith.EffectiveForm_1
namespace SubfieldCoordinates
open MvPolynomial V.SchemeSetting_1 SearchHeights_1

theorem siegel_scale_of_same_power_classes (E : List Sea_100) (x x' : ℕ → ℂ) (h : SamePowerClasses x x') (hs : siegel_scale_estimate E x) : siegel_scale_estimate E x' := by
  obtain ⟨y, hy⟩ := hs
  let f : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x).toRingHom
  let f' : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x').toRingHom
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ₁ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ := RingHom.kerLift f
  have hφ₁ : Function.Injective φ₁ := RingHom.kerLift_injective f
  let φ₂ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ :=
    Ideal.Quotient.lift (RingHom.ker f) f' fun a ha => (h a).mp ha
  have hφ₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mpr hd)
  let ι₁ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₁
  let ι₂ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₂
  let a : ℕ → FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) := fun j =>
    algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X j))
  have e₁ : ∀ j, ι₁ (a j) = x j := fun j => by
    simp only [ι₁, a, IsFractionRing.lift_algebraMap, φ₁, RingHom.kerLift_mk, f]; simp
  have e₂ : ∀ j, ι₂ (a j) = x' j := fun j => by
    simp only [ι₂, a, IsFractionRing.lift_algebraMap, φ₂, Ideal.Quotient.lift_mk, f']; simp
  obtain ⟨y', hy', -⟩ := transfer ι₁ ι₂ a E y (by simpa only [e₁, different_bound] using hy)
  exact ⟨y', by simpa only [e₂, different_bound] using hy'⟩

theorem exists_algebraic_solution_over_coordinates (E : List Sea_100) (x : ℕ → ℂ) (hs : siegel_scale_estimate E x) : ∃ y, (∀ c ∈ E, c.val (exists_iterate_close_to_constant x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i) := by
  obtain ⟨y, hy⟩ := hs
  let a : ℕ → IntermediateField.adjoin ℚ (Set.range x) := fun j =>
    ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have e : ∀ j, algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ (a j) = x j := fun _ => rfl
  obtain ⟨y', hy', halg⟩ := transfer (algebraMap _ ℂ) (algebraMap _ ℂ) a E y
    (by simpa only [e, different_bound] using hy)
  refine ⟨y', by simpa only [e, different_bound] using hy', fun i => ?_⟩
  obtain ⟨p, hp, hp0⟩ := halg i
  exact ⟨p, hp, by rwa [Polynomial.aeval_def]⟩

def valuation_of_directional_difference : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

def exists_homogeneous_dot_product (p : MvPolynomial ℕ ℤ) : Polynomial (MvPolynomial ℕ ℤ) := optionEquivLeft ℤ ℕ (rename valuation_of_directional_difference p)

theorem eval_option_specialization {S : Type} [CommRing S] (t : S) (x : ℕ → S) (p : MvPolynomial ℕ ℤ) :
    (exists_homogeneous_dot_product p).eval₂ (aeval (R := ℤ) x).toRingHom t = aeval (bound_of_adjoint_spectral_condition t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [exists_homogeneous_dot_product, rename_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [exists_homogeneous_dot_product] at *; rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    simp only [exists_homogeneous_dot_product] at *
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, rename_X]
    cases n with
    | zero => simp [valuation_of_directional_difference, optionEquivLeft_X_none, bound_of_adjoint_spectral_condition]
    | succ n => simp [valuation_of_directional_difference, optionEquivLeft_X_some, bound_of_adjoint_spectral_condition]

def homogeneous_system_of_integral_extension (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem coe_aeval_adjoin_3 (x : ℕ → ℂ) (r : MvPolynomial ℕ ℤ) : ((aeval (homogeneous_system_of_integral_extension x) r : IntermediateField.adjoin ℚ (Set.range x)) : ℂ) = aeval x r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, IntermediateField.coe_mul, hp, aeval_X, homogeneous_system_of_integral_extension]

theorem aeval_mapped_homogenization (x : ℕ → ℂ) (t : ℂ) (p : MvPolynomial ℕ ℤ) :
    Polynomial.aeval t ((exists_homogeneous_dot_product p).map (aeval (R := ℤ) (homogeneous_system_of_integral_extension x)).toRingHom) = aeval (bound_of_adjoint_spectral_condition t x) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← eval_option_specialization]
  congr 1
  ext r <;> simp [homogeneous_system_of_integral_extension]

theorem residue_algebraic_independent_iff (x : ℕ → ℂ) (t : ℂ) (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (p : MvPolynomial ℕ ℤ) : aeval (bound_of_adjoint_spectral_condition t x) p = 0 ↔ ∀ k, aeval x ((exists_homogeneous_dot_product p).coeff k) = 0 := by
  rw [← aeval_mapped_homogenization]
  constructor
  · intro h k
    have h0 := transcendental_iff.mp ht _ h
    have h1 := congrArg (fun q => ((q.coeff k : IntermediateField.adjoin ℚ (Set.range x)) : ℂ)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_aeval_adjoin_3,
      ZeroMemClass.coe_zero] at h1
    exact h1
  · intro h
    have h0 : (exists_homogeneous_dot_product p).map (aeval (R := ℤ) (homogeneous_system_of_integral_extension x)).toRingHom = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_aeval_adjoin_3, ZeroMemClass.coe_zero]
      exact h k
    rw [h0, map_zero]

theorem same_power_classes_prepend (x x' : ℕ → ℂ) (t t' : ℂ) (h : SamePowerClasses x x')
    (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (ht' : Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t') : SamePowerClasses (bound_of_adjoint_spectral_condition t x) (bound_of_adjoint_spectral_condition t' x') := by
  intro p
  rw [residue_algebraic_independent_iff x t ht, residue_algebraic_independent_iff x' t' ht']
  exact forall_congr' fun k => h _

end SubfieldCoordinates
end w_arith.EffectiveForm_1
