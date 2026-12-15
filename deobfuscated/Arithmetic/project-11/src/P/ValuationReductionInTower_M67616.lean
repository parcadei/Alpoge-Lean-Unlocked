import P.PrimeStabilizerCondition_M41859
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.FieldTheory.Finite.Basic

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.adic_valuation_bound_1
open CountingFields_1 Equiv Finset

universe u

theorem invariant_under_pow {α β : Type*} (c : Perm α) (f : α → β) (hf : ∀ x, f (c x) = f x) (n : ℕ)
    (x : α) :
    f ((c ^ n) x) = f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]

theorem image_card_le_fixed_image_card_add_one {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (c : Perm α)
    (hc : c.IsCycle) (f : α → β) (hf : ∀ x, f (c x) = f x) :
    #(univ.image f) ≤ #(c.supportᶜ.image f) + 1 := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty_support
  calc #(univ.image f) ≤ #(insert (f x₀) (c.supportᶜ.image f)) := by
        apply card_le_card
        intro b hb
        obtain ⟨x, -, rfl⟩ := mem_image.mp hb
        by_cases hx : x ∈ c.support
        · obtain ⟨n, rfl⟩ := (hc.sameCycle (Perm.mem_support.mp hx₀)
              (Perm.mem_support.mp hx)).exists_nat_pow_eq
          exact mem_insert.mpr (Or.inl (invariant_under_pow c f hf n x₀))
        · exact mem_insert_of_mem (mem_image_of_mem f (mem_compl.mpr hx))
    _ ≤ _ := card_insert_le _ _

theorem cycle_defect_eq_support_card_sub_one {α : Type*} [Fintype α] [DecidableEq α] {c : Perm α} (hc : c.IsCycle) :
    (c.cycleType.map (· - 1)).sum = #c.support - 1 := by
  simp [hc.cycleType]

theorem cycle_defect_add_image_card_le {α β : Type u} [Fintype α] [DecidableEq α] [DecidableEq β]
    (σ : Perm α) (f : α → β) (hf : ∀ x, f (σ x) = f x) :
    (σ.cycleType.map (· - 1)).sum + #(univ.image f) ≤ Fintype.card α := by
  induction σ using Perm.cycle_induction_on generalizing β with
  | base_one => simpa using card_image_le (s := (univ : Finset α)) (f := f)
  | base_cycles c hc =>
    have h1 := image_card_le_fixed_image_card_add_one c hc f hf
    have h2 := card_image_le (s := c.supportᶜ) (f := f)
    have h3 := hc.two_le_card_support
    rw [card_compl] at h2
    rw [cycle_defect_eq_support_card_sub_one hc]
    have h4 := card_le_univ c.support
    omega
  | induction_disjoint c τ hd hc _ hτ =>
    have hcx : ∀ x, x ∈ c.support → τ x = x := fun x hx =>
      (hd x).resolve_left (Perm.mem_support.mp hx)
    have hfc : ∀ x, f (c x) = f x := by
      intro x
      by_cases hx : x ∈ c.support
      · have := hf x
        rwa [Perm.mul_apply, hcx x hx] at this
      · rw [Perm.notMem_support.mp hx]
    let f' : α → β ⊕ α := fun x => if x ∈ c.support then Sum.inr x else Sum.inl (f x)
    have h_loc_6168 : ∀ x, x ∉ c.support → τ x ∉ c.support := by
      intro x hx h_le_367
      have h := hcx _ h_le_367
      rw [τ.injective h] at h_le_367
      exact hx h_le_367
    have hf' : ∀ x, f' (τ x) = f' x := by
      intro x
      by_cases hx : x ∈ c.support
      · rw [hcx x hx]
      · have h_le_367 := h_loc_6168 x hx
        simp only [f', if_neg hx, if_neg h_le_367]
        have := hf x
        rw [Perm.mul_apply, Perm.notMem_support.mp h_le_367] at this
        rw [this]
    have h_loc_17198 := hτ f' hf'
    have hsub : (c.supportᶜ.image f).disjSum c.support ⊆ univ.image f' := by
      intro y hy
      rcases mem_disjSum.mp hy with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        exact mem_image.mpr ⟨x, mem_univ _, by simp only [f', if_neg (mem_compl.mp hx)]⟩
      · exact mem_image.mpr ⟨a, mem_univ _, by simp only [f', if_pos ha]⟩
    have h5 := card_le_card hsub
    rw [card_disjSum] at h5
    have h1 := image_card_le_fixed_image_card_add_one c hc f hfc
    have h3 := hc.two_le_card_support
    rw [hd.cycleType_mul, Multiset.map_add, Multiset.sum_add, cycle_defect_eq_support_card_sub_one hc]
    omega

section indexed_field_extension_principle
open NumberField IsDedekindDomain Polynomial

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def valuation_reduction_in_tower (w : HeightOneSpectrum (𝓞 L)) (τ : K →ₐ[ℚ] L) : 𝓞 K →+* 𝓞 L ⧸ w.asIdeal :=
  (Ideal.Quotient.mk w.asIdeal).comp (RingOfIntegers.mapRingHom τ.toRingHom)

theorem tower_reduction_eq_quotient (w : HeightOneSpectrum (𝓞 L)) (τ : K →ₐ[ℚ] L) (x : 𝓞 K) :
    valuation_reduction_in_tower w τ x = Ideal.Quotient.mk w.asIdeal (RingOfIntegers.mapRingHom τ.toRingHom x) := rfl

theorem valuation_reduction_arrow_congr {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[ℚ] L} (hσ : prime_stabilizer_condition w σ)
    (τ : K →ₐ[ℚ] L) : valuation_reduction_in_tower w (AlgEquiv.arrowCongr AlgEquiv.refl σ τ) = valuation_reduction_in_tower w τ := by
  ext x
  rw [tower_reduction_eq_quotient, tower_reduction_eq_quotient, Ideal.Quotient.eq,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
  convert hσ (RingOfIntegers.mapRingHom τ.toRingHom x) using 2
  first
  | rfl
  | (rw [RingOfIntegers.coe_eq_algebraMap, map_sub];
      simp [AlgEquiv.arrowCongr, RingOfIntegers.coe_eq_algebraMap])

theorem exists_frobenius_lift [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hlo_148 : (p : 𝓞 L) ∈ w.asIdeal) : ∃ g : L ≃ₐ[ℚ] L, ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p := by
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI := Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)
  haveI := w.isPrime
  haveI := w.isMaximal
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := by
    first
    | infer_instance
    | exact Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) w.asIdeal
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hw : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under_def, Ideal.mem_comap,
        map_natCast]
    exact hlo_148
  have hcard : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [hw, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  refine ⟨g, fun y z hz => ?_⟩
  have h := hg y
  rw [hcard] at h
  rw [← map_pow, Ideal.Quotient.eq]
  convert h using 2
  apply RingOfIntegers.ext
  rw [hz]
  exact (algebraMap_galRestrict_apply ℤ g y).symm

theorem valuation_reduction_eq_of_agree {w : HeightOneSpectrum (𝓞 L)} {τ τ' : K →ₐ[ℚ] L} {x : 𝓞 K}
    (h : τ' (x : K) = τ (x : K)) : valuation_reduction_in_tower w τ' x = valuation_reduction_in_tower w τ x := by
  rw [tower_reduction_eq_quotient, tower_reduction_eq_quotient]
  congr 1
  exact RingOfIntegers.ext h

theorem frobenius_power_reduction {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} {g : L ≃ₐ[ℚ] L}
    (hg : ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p) (τ : K →ₐ[ℚ] L) (i : ℕ)
      (x : 𝓞 K) :
    valuation_reduction_in_tower w (((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ) x = valuation_reduction_in_tower w τ x ^ (p ^ i) := by
  induction i with
  | zero =>
    simp only [pow_zero, pow_one]
    exact valuation_reduction_eq_of_agree (K := K) (w := w) rfl
  | succ i ih =>
    rw [tower_reduction_eq_quotient, hg (RingOfIntegers.mapRingHom
      ((((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ).toRingHom) x), ← tower_reduction_eq_quotient, ih, ← pow_mul,
      pow_succ]
    simp [pow_succ', AlgEquiv.mul_apply]

theorem frobenius_power_kernel_eq {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} (hp : p.Prime) {g : L ≃ₐ[ℚ] L}
    (hg : ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p) (τ : K →ₐ[ℚ] L) (i : ℕ) :
    RingHom.ker (valuation_reduction_in_tower w (((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ)) =
        RingHom.ker (valuation_reduction_in_tower w τ) := by
  haveI := w.isPrime
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, frobenius_power_reduction hg]
  exact pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)

theorem frobenius_reduction_compatibility {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} (hp : p.Prime)
    (hlo_148 : (p : 𝓞 L) ∈ w.asIdeal)
    {g : L ≃ₐ[ℚ] L} (hg : ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p) (τ : K →ₐ[ℚ] L) {f : ℕ}
    (hf : Nat.card (𝓞 K ⧸ RingHom.ker (valuation_reduction_in_tower w τ)) = p ^ f) {i j : ℕ} (hij : i < j) (hj : j < f)
    (h : valuation_reduction_in_tower w (((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ) =
      valuation_reduction_in_tower w (((g ^ j : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ)) : False := by
  classical
  haveI := w.isPrime
  haveI := Fact.mk hp
  haveI : CharP (𝓞 L ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hlo_148)
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  have hk : k ≠ 0 := by omega
  have scaled_root_bound : ∀ x, valuation_reduction_in_tower w τ x ^ (p ^ k) = valuation_reduction_in_tower w τ x := by
    intro x
    have h1 := congrArg (fun r => r x) h
    simp only [frobenius_power_reduction hg] at h1
    rw [pow_add, mul_comm, pow_mul] at h1
    have h2 : (valuation_reduction_in_tower w τ x - valuation_reduction_in_tower w τ x ^ p ^ k) ^ p ^ i = 0 := by
      rw [sub_pow_char_pow, h1, sub_self]
    exact (sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.mp h2)).symm
  haveI : Finite (𝓞 K ⧸ RingHom.ker (valuation_reduction_in_tower w τ)) :=
    Nat.finite_of_card_ne_zero (by rw [hf]; exact pow_ne_zero _ hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ RingHom.ker (valuation_reduction_in_tower w τ))
  have int_109 : #(univ.image (RingHom.kerLift (valuation_reduction_in_tower w τ))) = p ^ f := by
    rw [card_image_of_injective _ (RingHom.kerLift_injective _), card_univ,
        Fintype.card_eq_nat_card, hf]
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  have eva_108 := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 L ⧸ w.asIdeal) hk hp.one_lt
  have hsub : (univ.image (RingHom.kerLift (valuation_reduction_in_tower w τ))).val ⊆
      (X ^ p ^ k - X : (𝓞 L ⧸ w.asIdeal)[X]).roots := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := mem_image.mp (Finset.mem_val.mp hz)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.kerLift_mk, mem_roots eva_108, IsRoot, eval_sub, eval_pow, eval_X, scaled_root_bound, sub_self]
  have h3 := card_le_degree_of_subset_roots hsub
  have h4 : (X ^ p ^ k - X : (𝓞 L ⧸ w.asIdeal)[X]).natDegree ≤ p ^ k :=
    (natDegree_sub_le _ _).trans (by
      rw [natDegree_X_pow, natDegree_X]
      exact max_le le_rfl (Nat.one_le_pow _ _ hp.pos))
  have h5 : p ^ k < p ^ f := Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [int_109] at h3
  omega

theorem exists_embedding_reduction_ker_eq [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L)) (τ₀ : K →ₐ[ℚ] L)
    (P : Ideal (𝓞 K))
    [P.IsPrime] (hP : P.under ℤ = w.asIdeal.under ℤ) : ∃ τ : K →ₐ[ℚ] L,
        RingHom.ker (valuation_reduction_in_tower w τ) = P := by
  haveI := w.isPrime
  letI : Algebra (𝓞 K) (𝓞 L) := (RingOfIntegers.mapRingHom τ₀.toRingHom).toAlgebra
  haveI : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun x => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.IsIntegral (𝓞 K) (𝓞 L) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ℤ) x).tower_top⟩
  have hinj : Function.Injective (RingOfIntegers.mapRingHom τ₀.toRingHom) := fun a b h =>
    RingOfIntegers.ext (τ₀.injective (by simpa using congrArg (fun z : 𝓞 L => (z : L)) h))
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 L))
    (Ideal.comap_bot_le_of_injective _ hinj)
  have h_mem_1677 : Q.under ℤ = w.asIdeal.under ℤ := by rw [← hP, ← hQP, Ideal.under_under]
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI := Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 L) (L ≃ₐ[ℚ] L) Q w.asIdeal h_mem_1677
  refine ⟨((g : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ₀, ?_⟩
  ext x
  have hx : RingOfIntegers.mapRingHom ((((g : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ₀).toRingHom) x =
      g • algebraMap (𝓞 K) (𝓞 L) x := by
    apply RingOfIntegers.ext
    exact (algebraMap_galRestrict_apply ℤ g (algebraMap (𝓞 K) (𝓞 L) x)).symm
  rw [RingHom.mem_ker, tower_reduction_eq_quotient, Ideal.Quotient.eq_zero_iff_mem, hx, hg,
    Ideal.smul_mem_pointwise_smul_iff, ← hQP, Ideal.under_def, Ideal.mem_comap]

theorem ramification_pow_dvd_discr (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    [(Ideal.span {(p : ℤ)}).IsMaximal] :
    (p : ℤ) ^ (∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        (q.1.ramificationIdx ℤ - 1) * q.1.inertiaDeg ℤ) ∣
      discr K := by
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have is_unit_of_matrix_base_change : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hdvd : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      q.1 ^ (q.1.ramificationIdx ℤ - 1) ∣ differentIdeal ℤ (𝓞 K) := by
    intro q
    haveI := q.2.1
    haveI := q.2.2
    refine pow_sub_one_dvd_differentIdeal ℤ q.1 _ hp0 ?_
    have h := pow_multiplicity_dvd q.1 ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)))
    rwa [← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ q.1 is_unit_of_matrix_base_change] at h
  have hmax : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.IsMaximal := fun q => by
    haveI := q.2.1
    haveI := q.2.2
    exact Ideal.IsMaximal.of_liesOver_isMaximal q.1 (Ideal.span {(p : ℤ)})
  have height_bound_prod : (∏ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1 ^ (q.1.ramificationIdx ℤ - 1)) ∣
      differentIdeal ℤ (𝓞 K) :=
    Finset.prod_dvd_of_coprime (fun a _ b _ hab => (Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne (hmax a) (hmax b) fun h => hab (Subtype.ext h))).pow)
      fun q _ => hdvd q
  have h := map_dvd Ideal.absNorm height_bound_prod
  rw [NumberField.absNorm_differentIdeal K (𝓞 K), map_prod] at h
  have hnorm : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      Ideal.absNorm (q.1 ^ (q.1.ramificationIdx ℤ - 1)) =
          p ^ ((q.1.ramificationIdx ℤ - 1) * q.1.inertiaDeg ℤ) := by
    intro q
    haveI := q.2.1
    haveI := q.2.2
    rw [map_pow, ← Ideal.natAbs_pow_inertiaDeg (p : ℤ) q.1, Int.natAbs_natCast, ← pow_mul, mul_comm]
  simp only [hnorm, Finset.prod_pow_eq_pow_sum] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact h

end indexed_field_extension_principle

end ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel.adic_valuation_bound_1

namespace ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel
open CountingFields_1 NumberField IsDedekindDomain Finset NumberFieldIdeals_1.ArithmeticModel.adic_valuation_bound_1

theorem adic_valuation_bound : adic_valuation_bound_1 := by
  intro K L _ _ _ _ _ w p σ hp hlo_148 hσ
  classical
  have hidx : automorphism_index K σ = ((Equiv.Perm.cycleType (α := K →ₐ[ℚ] L)
      (AlgEquiv.arrowCongr AlgEquiv.refl σ)).map (· - 1)).sum := by
    unfold automorphism_index
    congr!
  have h0 := cycle_defect_add_image_card_le (AlgEquiv.arrowCongr AlgEquiv.refl σ : Equiv.Perm (K →ₐ[ℚ] L))
    (fun _ => ()) fun _ => rfl
  rcases isEmpty_or_nonempty (K →ₐ[ℚ] L) with hE | eva_108
  · rw [Fintype.card_eq_zero] at h0
    have h2 : automorphism_index K σ = 0 := by omega
    rw [h2, pow_zero]
    exact one_dvd _
  obtain ⟨τ₀⟩ := eva_108
  haveI hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  haveI := w.isPrime
  have hw : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under_def, Ideal.mem_comap,
        map_natCast]
    exact hlo_148
  obtain ⟨g, hg⟩ := exists_frobenius_lift w hp hlo_148
  have hτ : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ∃ τ : K →ₐ[ℚ] L,
      RingHom.ker (valuation_reduction_in_tower w τ) = q.1 := fun q => by
    haveI := q.2.1
    exact exists_embedding_reduction_ker_eq w τ₀ q.1 (by rw [hw]; exact q.2.2.over.symm)
  choose h_arg_1566 h_ne_zero_910 using hτ
  have h_mem_680 : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      Nat.card (𝓞 K ⧸ RingHom.ker (valuation_reduction_in_tower w (h_arg_1566 q))) = p ^ q.1.inertiaDeg ℤ := fun q => by
    haveI := q.2.1
    haveI := q.2.2
    rw [h_ne_zero_910 q, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.natAbs_pow_inertiaDeg (p : ℤ) q.1, Int.natAbs_natCast]
  let Φ : (Σ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Fin (q.1.inertiaDeg ℤ)) →
      (𝓞 K →+* 𝓞 L ⧸ w.asIdeal) := fun s =>
    valuation_reduction_in_tower w (((g ^ (s.2 : ℕ) : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp (h_arg_1566 s.1))
  have hΦ : Function.Injective Φ := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    have hq : q = q' := by
      apply Subtype.ext
      have h1 := congrArg RingHom.ker h
      simp only [Φ] at h1
      rwa [frobenius_power_kernel_eq hp hg, frobenius_power_kernel_eq hp hg, h_ne_zero_910, h_ne_zero_910] at h1
    subst hq
    have hij : (i : ℕ) = j := by
      by_contra eva_108
      rcases Nat.lt_or_gt_of_ne eva_108 with hlt | hlt
      · exact frobenius_reduction_compatibility hp hlo_148 hg (h_arg_1566 q) (h_mem_680 q) hlt j.2 h
      · exact frobenius_reduction_compatibility hp hlo_148 hg (h_arg_1566 q) (h_mem_680 q) hlt i.2 h.symm
    rw [Fin.ext hij]
  have hsum : ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ ≤
      #(univ.image (valuation_reduction_in_tower (K := K) w)) := by
    calc ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ =
          Fintype.card (Σ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Fin (q.1.inertiaDeg ℤ)) := by
          simp [Fintype.card_sigma]
      _ = #(univ.image Φ) := by rw [card_image_of_injective _ hΦ, card_univ]
      _ ≤ #(univ.image (valuation_reduction_in_tower (K := K) w)) := card_le_card fun r hr => by
          obtain ⟨s, -, rfl⟩ := mem_image.mp hr
          exact mem_image_of_mem _ (mem_univ _)
  have key := cycle_defect_add_image_card_le (AlgEquiv.arrowCongr AlgEquiv.refl σ : Equiv.Perm (K →ₐ[ℚ] L))
      (valuation_reduction_in_tower (K := K) w)
    (valuation_reduction_arrow_congr hσ)
  have h_loc_22474 : Fintype.card (K →ₐ[ℚ] L) = Module.finrank ℚ K := by
    rw [Fintype.card_eq_nat_card]
    exact AlgHom.natCard_of_splits ℚ K L fun x => by
      rw [← minpoly.algHom_eq τ₀ τ₀.injective x]
      exact Normal.splits inferInstance (τ₀ x)
  have hef : ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = Module.finrank ℚ K := by
    rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
  have h1 : ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (q.1.ramificationIdx ℤ - 1) *
      q.1.inertiaDeg ℤ + ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ = ∑ q :
          (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    haveI := q.2.1
    have he : 0 < q.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
    obtain ⟨k, hk⟩ : ∃ k, q.1.ramificationIdx ℤ = k + 1 := ⟨q.1.ramificationIdx ℤ - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, add_mul, one_mul]
  have hle : automorphism_index K σ ≤ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (q.1.ramificationIdx ℤ - 1) * q.1.inertiaDeg ℤ := by
    rw [hidx]
    omega
  exact (pow_dvd_pow _ hle).trans (ramification_pow_dvd_discr K hp)

end ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel
