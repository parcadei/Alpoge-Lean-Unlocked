module
public import P.ExistsAlgClosedValuationExtension_M83298

@[expose] public section

noncomputable section
open Matrix Module

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime.submodule_fg_of_finite_dimensional_containment

theorem exists_integer_of_denominator_dvd_1 {x : ℚ} {m : ℕ} (h : x.den ∣ m) : ∃ z : ℤ, x * m = z := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩

theorem padic_norm_mul_le_one_of_den_dvd (p : ℕ) [Fact p.Prime] {x : ℚ} {m : ℕ} (h : x.den ∣ m) :
    padicNorm p (x * m) ≤ 1 := by
  obtain ⟨z, hz⟩ := exists_integer_of_denominator_dvd_1 h
  rw [hz]
  exact padicNorm.of_int z

theorem padic_norm_mul_le_one (p : ℕ) [Fact p.Prime] {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x * y) ≤ 1 := by
  rw [padicNorm.mul]
  exact (mul_le_mul hx hy (padicNorm.nonneg y) zero_le_one).trans_eq (one_mul 1)

theorem denominator_dvd_matrix_product {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) {i : ι} (hi : i ∈ s)
    (a b : κ) : (f i a b).den ∣ ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den :=
  ((Finset.dvd_prod_of_mem (fun b => (f i a b).den) (Finset.mem_univ b)).trans
    (Finset.dvd_prod_of_mem (fun a => ∏ b, (f i a b).den) (Finset.mem_univ a))).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ a, ∏ b, (f i a b).den) hi)

theorem matrix_denominator_product_ne_zero {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) :
    ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _

def prime_matrix_lattice {κ : Type} [Fintype κ] (M : Nat.Primes → Matrix κ κ ℚ) (D : ℕ) : Submodule ℤ (κ → ℤ) where
  carrier := {y | ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1}
  add_mem' := by
    intro y z hy hz
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    intro q a
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h : (fun c => (((y + z) c : ℤ) : ℚ) / D) = (fun c => (y c : ℚ) / D) + fun c => (z c : ℚ) / D := by
      funext c
      simp [add_div]
    rw [h, mulVec_add, Pi.add_apply]
    exact padicNorm.nonarchimedean.trans (max_le (hy q a) (hz q a))
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro q a
    simp [mulVec, dotProduct]
  smul_mem' := by
    intro m y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro q a
    have h : (fun c => (((m • y) c : ℤ) : ℚ) / D) = (m : ℚ) • fun c => (y c : ℚ) / D := by
      funext c
      simp [mul_div_assoc]
    rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    exact padic_norm_mul_le_one q (padicNorm.of_int m) (hy q a)

theorem mem_lattice_iff_padic_bounds {κ : Type} [Fintype κ] {M : Nat.Primes → Matrix κ κ ℚ} {D : ℕ} {y : κ → ℤ} :
    y ∈ prime_matrix_lattice M D ↔ ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1 :=
  Iff.rfl

end w_arith.V.weighted_order_bound.is_surjective_mod_prime.submodule_fg_of_finite_dimensional_containment

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open w_arith.V.weighted_order_bound.is_surjective_mod_prime.submodule_fg_of_finite_dimensional_containment

theorem absolute_value_independence_condition_holds : exists_simultaneous_padic_basis_change := by
  intro κ _ _ M hfin dif_105
  classical
  have hF : ∀ q : Nat.Primes, Fact (q : ℕ).Prime := fun q => ⟨q.2⟩
  have hS : ∀ q, M q ∈ hfin.toFinset := fun q => hfin.mem_toFinset.2 ⟨q, rfl⟩
  obtain ⟨N, hN, lie_103⟩ : ∃ N : ℕ, (∀ q a b, (M q a b).den ∣ N) ∧ N ≠ 0 :=
    ⟨_, fun q a b => denominator_dvd_matrix_product _ id (hS q) a b, matrix_denominator_product_ne_zero _ id⟩
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℕ, (∀ q a b, ((M q)⁻¹ a b).den ∣ D) ∧ D ≠ 0 :=
    ⟨_, fun q a b => denominator_dvd_matrix_product _ (·⁻¹) (hS q) a b, matrix_denominator_product_ne_zero _ (·⁻¹)⟩
  obtain ⟨E, hE, h_loc_1940⟩ : ∃ E : ℕ, (∀ p q a b, ((M p * (M q)⁻¹) a b).den ∣ E) ∧ E ≠ 0 :=
    ⟨_, fun p q a b => denominator_dvd_matrix_product (i := (M p, M q)) (hfin.toFinset ×ˢ hfin.toFinset)
      (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹) (Finset.mem_product.2 ⟨hS p, hS q⟩) a b,
      matrix_denominator_product_ne_zero (hfin.toFinset ×ˢ hfin.toFinset) (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹)⟩
  have h_ne_zero_248 : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have h_loc_4797 : ∀ y : κ → ℤ, ((D * N : ℕ) : ℤ) • y ∈ prime_matrix_lattice M D := by
    intro y
    rw [mem_lattice_iff_padic_bounds]
    intro q a
    have := hF q
    simp only [mulVec, dotProduct]
    refine padicNorm.sum_le' (fun c _ => ?_) zero_le_one
    have h : M q a c * ((((((D * N : ℕ) : ℤ) • y) c : ℤ) : ℚ) / D) = M q a c * N * y c := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [h]
    exact padic_norm_mul_le_one q (padic_norm_mul_le_one_of_den_dvd q (hN q a c)) (padicNorm.of_int _)
  have hrank : finrank ℤ (prime_matrix_lattice M D) = Fintype.card κ := by
    refine le_antisymm ((Submodule.finrank_le _).trans (by simp)) ?_
    let f : (κ → ℤ) →ₗ[ℤ] prime_matrix_lattice M D :=
      LinearMap.codRestrict _ (((D * N : ℕ) : ℤ) • LinearMap.id) fun y => by
        rw [LinearMap.smul_apply, LinearMap.id_apply]
        exact h_loc_4797 y
    have hf : Function.Injective f := by
      intro y z h
      funext c
      simpa [f, hD0, lie_103] using congrFun (congrArg Subtype.val h) c
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let b := (finBasisOfFinrankEq ℤ (prime_matrix_lattice M D) hrank).reindex (Fintype.equivFin κ).symm
  let B : Matrix κ κ ℚ := Matrix.of fun c j => ((b j : κ → ℤ) c : ℚ) / D
  have h_loc_10914 : ∀ (y : κ → ℤ) (hy : y ∈ prime_matrix_lattice M D),
      B *ᵥ (fun j => (b.repr ⟨y, hy⟩ j : ℚ)) = fun c => (y c : ℚ) / D := by
    intro y hy
    funext c
    have h := congrArg (fun z : prime_matrix_lattice M D => ((z : κ → ℤ) c : ℚ)) (b.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul] at h
    rw [← h]
    simp only [B, mulVec, dotProduct, of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : IsUnit B.det := by
    let C : Matrix κ κ ℚ := Matrix.of fun j m => (b.repr ⟨_, h_loc_4797 (Pi.single m 1)⟩ j : ℚ)
    refine isUnit_det_of_right_inverse (B := (N : ℚ)⁻¹ • C) ?_
    ext c m
    have h := congrFun (h_loc_10914 _ (h_loc_4797 (Pi.single m 1))) c
    simp only [mulVec, dotProduct] at h
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_apply]
    simp only [C, of_apply]
    rw [h, one_apply]
    have h_loc_21562 : (N : ℚ) ≠ 0 := by exact_mod_cast lie_103
    split_ifs with commute_adjoin_of_commute_pow
    · subst commute_adjoin_of_commute_pow
      simp
      field_simp
    · simp [commute_adjoin_of_commute_pow]
  refine ⟨B, hB.ne_zero, fun q a a' => ⟨?_, ?_⟩⟩
  · have h := (b a').2
    rw [mem_lattice_iff_padic_bounds] at h
    simpa [B, mul_apply, mulVec, dotProduct] using h q a
  · have := hF q
    obtain ⟨z, hz⟩ : ∃ z : κ → ℤ, ∀ c, (M q)⁻¹ c a' * D = z c :=
      ⟨fun c => (exists_integer_of_denominator_dvd_1 (hD q c a')).choose,
        fun c => (exists_integer_of_denominator_dvd_1 (hD q c a')).choose_spec⟩
    obtain ⟨s, e, hs0, hsq, h_le_329⟩ : ∃ s e : ℕ, 0 < s ∧ ¬ (q : ℕ) ∣ s ∧ (q : ℕ) ^ e * s = E :=
      ⟨_, _, Nat.ordCompl_pos _ h_loc_1940, Nat.not_dvd_ordCompl q.2 h_loc_1940, Nat.ordProj_mul_ordCompl_eq_self E q⟩
    have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs0.ne'
    let y : κ → ℤ := fun c => (s : ℤ) * z c
    have hyx : (fun c => (y c : ℚ) / D) = (s : ℚ) • fun c => (M q)⁻¹ c a' := by
      funext c
      simp only [y, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [← hz c]
      field_simp
    have hy : y ∈ prime_matrix_lattice M D := by
      rw [mem_lattice_iff_padic_bounds]
      intro p a''
      have := hF p
      rw [hyx, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hcol : (M p *ᵥ fun c => (M q)⁻¹ c a') a'' = (M p * (M q)⁻¹) a'' a' := by
        simp [mulVec, dotProduct, mul_apply]
      rw [hcol]
      by_cases hpq : p = q
      · subst hpq
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (dif_105 p)), one_apply]
        split_ifs <;> simp [padicNorm.of_nat]
      · have hP : padicNorm p (((q : ℕ) ^ e : ℕ) : ℚ) = 1 := by
          rw [padicNorm.nat_eq_one_iff]
          intro h
          exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (p.2.dvd_of_dvd_pow h)))
        have tan_101 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
        have h : (s : ℚ) * (M p * (M q)⁻¹) a'' a' = (M p * (M q)⁻¹) a'' a' * E / (((q : ℕ) ^ e : ℕ) : ℚ) := by
          rw [← h_le_329]
          push_cast
          field_simp
        rw [h, padicNorm.div, hP, div_one]
        exact padic_norm_mul_le_one_of_den_dvd p (hE p q a'' a')
    have hc := h_loc_10914 y hy
    rw [hyx] at hc
    have hinv : (s : ℚ) • (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') = fun j => (b.repr ⟨y, hy⟩ j : ℚ) := by
      rw [← mulVec_smul, ← hc, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
    have hk : (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a = (b.repr ⟨y, hy⟩ a : ℚ) / s := by
      rw [eq_div_iff hs', mul_comm]
      simpa using congrFun hinv a
    have hentry : (B⁻¹ * (M q)⁻¹) a a' = (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a := by
      simp [mulVec, dotProduct, mul_apply]
    rw [Matrix.mul_inv_rev, hentry, hk, padicNorm.div, (padicNorm.nat_eq_one_iff s).2 hsq, div_one]
    exact padicNorm.of_int _

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
