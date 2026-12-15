import P.ExistsBoundedConjugateCocharacter_M13579

noncomputable section
namespace w_arith.UniformTestBounds.AdjoinBasis
open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def S (R : Subring K) : Subring K[X] := (mapRingHom R.subtype).range

theorem descent_membership_iff {R : Subring K} {a : K[X]} : a ∈ S R ↔ ∀ j, a.coeff j ∈ R := by
  simp only [S, mem_map_range, Subring.range_subtype]

def T (R : Subring K) : Subring K[X][Y] := (mapRingHom (S R).subtype).range

theorem mem_coordinate_space_iff {R : Subring K} {p : K[X][Y]} : p ∈ T R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  simp only [T, mem_map_range, Subring.range_subtype, descent_membership_iff]

theorem constant_constant_mem {R : Subring K} {a : K} (ha : a ∈ R) : C (C a) ∈ T R :=
  ⟨C ⟨C a, ⟨C ⟨a, ha⟩, by simp⟩⟩, by simp⟩

theorem constant_variable_mem (R : Subring K) : (C X : K[X][Y]) ∈ T R := ⟨C ⟨X, ⟨X, by simp⟩⟩, by simp⟩

theorem outer_variable_mem (R : Subring K) : (X : K[X][Y]) ∈ T R := ⟨X, by simp⟩

theorem aeval_mem_of_integral_coeffs {R : Subring K} {φ : L} {s : Set L} (hφ : φ ∈ s) {a : K[X]} (ha : a ∈ S R) :
    aeval φ a ∈ gen R s := by
  rw [a.as_sum_support_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aeval_C, aeval_X]
  exact Subring.mul_mem _ (algebra_map_mem_gen_1 (descent_membership_iff.1 ha j)) (Subring.pow_mem _ (coordinate_mem_generated_field hφ) _)

variable {m : ℕ}

theorem aeval_aeval_mem_subring (c : AnalyticLocalSection K L m) {R : Subring K} {p : K[X][Y]} (hp : p ∈ T R) : c.val p ∈ gen R {c.φ, c.z} := by
  simp only [AnalyticLocalSection.val]
  rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (aeval_mem_of_integral_coeffs (by simp) (descent_membership_iff.2 fun j => mem_coordinate_space_iff.1 hp i j))
    (Subring.pow_mem _ (coordinate_mem_generated_field (by simp)) _)

theorem exists_valuation_parameter_2 (c : AnalyticLocalSection K L m) {R : Subring K} {y : L} (hy : y ∈ gen R {c.φ, c.z}) :
    ∃ p ∈ T R, c.val p = y := by
  have : gen R {c.φ, c.z} ≤ (T R).map (aevalAeval c.φ c.z).toRingHom := by
    refine gen_mono_of_span_le.2 ⟨fun a ha => ⟨C (C a), constant_constant_mem ha, by simp⟩, ?_⟩
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, constant_variable_mem R, by simp⟩, ⟨X, outer_variable_mem R, by simp⟩⟩
  obtain ⟨p, hp, e⟩ := this hy
  exact ⟨p, hp, e⟩

theorem reduce (c : AnalyticLocalSection K L m) {R : Subring K} (monic : c.G.Monic) (root : c.val c.G = 0) (hG : c.G ∈ T R)
    {p : K[X][Y]} (hp : p ∈ T R) : ∃ r ∈ T R, r.degree < c.G.degree ∧ c.val r = c.val p := by
  refine ⟨p %ₘ c.G, ?_, degree_modByMonic_lt p monic, ?_⟩
  · obtain ⟨p₀, e₀⟩ := hp; obtain ⟨G₀, e₁⟩ := hG
    have m₀ : G₀.Monic := monic_of_injective (S R).subtype_injective (by
      have e := e₁; simp only [coe_mapRingHom] at e; rw [e]; exact monic)
    refine ⟨p₀ %ₘ G₀, ?_⟩
    simp only [coe_mapRingHom] at e₀ e₁ ⊢
    rw [map_modByMonic _ m₀, e₀, e₁]
  · have := congrArg (aevalAeval c.φ c.z) (modByMonic_add_div p c.G)
    simp only [AnalyticLocalSection.val] at root ⊢
    rw [map_add, map_mul, root, zero_mul, add_zero] at this
    exact this

section field
variable (c : AnalyticLocalSection K L m)

abbrev α : K[X] →+* K⟮c.φ⟯ := (aeval (AdjoinSimple.gen K c.φ)).toRingHom

theorem coe_polynomial_map_eq_aeval_1 (a : K[X]) : (α c a : L) = aeval c.φ a := by
  have := aeval_algHom_apply (K⟮c.φ⟯).val (AdjoinSimple.gen K c.φ) a
  simpa using this.symm

theorem injective_of_transcendental_1 (tr : Transcendental K c.φ) : Function.Injective (α c) := fun a b e => by
  have := congrArg (fun x : K⟮c.φ⟯ => (x : L)) e
  simp only [coe_polynomial_map_eq_aeval_1] at this
  exact transcendental_iff_injective.1 tr this

theorem aeval_map_equiv (p : K[X][Y]) : aeval c.z (p.map (α c)) = c.val p := by
  have : ((aeval c.z : K⟮c.φ⟯[X] →ₐ[K⟮c.φ⟯] L).toRingHom.comp (mapRingHom (α c))) =
      (aevalAeval c.φ c.z : K[X][Y] →ₐ[K] L).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp
    · simp
  exact congrArg (fun f => f p) this

theorem finrank_pos_of_monic_relation (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L) (root : c.val c.G = 0) :
    0 < finrank K⟮c.φ⟯ L := by
  by_contra h0
  have h1 : c.G = 1 := eq_one_of_monic_natDegree_zero monic (by omega)
  rw [h1] at root
  simp [AnalyticLocalSection.val] at root

theorem minimal_polynomial_degree_over_adjoin (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L)
    (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) :
    IsIntegral K⟮c.φ⟯ c.z ∧ (minpoly K⟮c.φ⟯ c.z).natDegree = c.G.natDegree := by
  have : FiniteDimensional K⟮c.φ⟯ L := Module.finite_of_finrank_pos (finrank_pos_of_monic_relation c monic degree root)
  have hz : IsIntegral K⟮c.φ⟯ c.z := .of_finite _ _
  have htop : K⟮c.φ⟯⟮c.z⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact top
  refine ⟨hz, ?_⟩
  rw [degree, ← adjoin.finrank hz, htop, finrank_top']

theorem eval_eq_zero_iff_dvd (tr : Transcendental K c.φ) (monic : c.G.Monic) (degree : c.G.natDegree = finrank K⟮c.φ⟯ L)
    (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) (p : K[X][Y]) : c.val p = 0 ↔ c.G ∣ p := by
  obtain ⟨hz, exists_weighted_homogeneous_monic_relation⟩ := minimal_polynomial_degree_over_adjoin c monic degree root top
  constructor
  · intro h0
    rw [← modByMonic_eq_zero_iff_dvd monic]
    by_contra hr
    have e : c.val (p %ₘ c.G) = 0 := by
      have := congrArg (aevalAeval c.φ c.z) (modByMonic_add_div p c.G)
      simp only [AnalyticLocalSection.val] at root h0 ⊢
      rw [map_add, map_mul, root, zero_mul, add_zero, h0] at this
      exact this
    have hr' : (p %ₘ c.G).map (α c) ≠ 0 := by
      rwa [Ne, Polynomial.map_eq_zero_iff (injective_of_transcendental_1 c tr)]
    have h1 := minpoly.degree_le_of_ne_zero K⟮c.φ⟯ c.z hr' (by rw [aeval_map_equiv]; exact e)
    rw [degree_map_eq_of_injective (injective_of_transcendental_1 c tr)] at h1
    have h2 := degree_modByMonic_lt p monic
    rw [degree_eq_natDegree (minpoly.ne_zero hz), exists_weighted_homogeneous_monic_relation, ← degree_eq_natDegree monic.ne_zero] at h1
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  · rintro ⟨q, rfl⟩
    simp only [AnalyticLocalSection.val] at root ⊢
    rw [map_mul, root, zero_mul]

theorem eval_derivative_ne_zero_1 [CharZero K] (tr : Transcendental K c.φ) (monic : c.G.Monic)
    (degree : c.G.natDegree = finrank K⟮c.φ⟯ L) (root : c.val c.G = 0) (top : K⟮c.φ, c.z⟯ = ⊤) :
    c.val (derivative c.G) ≠ 0 := by
  intro h
  have hd := (eval_eq_zero_iff_dvd c tr monic degree root top _).1 h
  have n0 : c.G.natDegree ≠ 0 := by rw [degree]; exact (finrank_pos_of_monic_relation c monic degree root).ne'
  have eva_108 : derivative c.G ≠ 0 := fun h' => n0 (derivative_eq_zero.1 h')
  have h1 := Polynomial.natDegree_le_of_dvd hd eva_108
  have h2 := natDegree_derivative_lt n0
  omega

end field
end w_arith.UniformTestBounds.AdjoinBasis
