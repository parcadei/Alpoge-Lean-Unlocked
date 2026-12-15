module
public import P.BoundedAdjointLatticeOfIntertwining_M47958

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

namespace prime_reduction_criterion

def polynomial_index_set (f : ℤ[X]) (l : ℕ) : Finset ℕ :=
  {c ∈ Finset.range (l ^ 2) | c.Coprime (l ^ 2) ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((c : ℕ) : ℤ)}

theorem primorial_succ_1 (z : ℕ) :
    primorial (z + 1) = primorial z * if (z + 1).Prime then z + 1 else 1 := by
  show ∏ p ∈ Finset.range (z + 1 + 1) with p.Prime, p = (∏ p ∈ Finset.range (z + 1) with p.Prime, p) * _
  rw [Finset.prod_filter, Finset.prod_range_succ, ← Finset.prod_filter]

theorem dvd_eval_iff_of_mod_eq (f : ℤ[X]) {n k a : ℕ} (h : k ≡ a [MOD n]) {d : ℤ} (hd : d ∣ (n : ℤ)) :
    d ∣ f.eval (k : ℤ) ↔ d ∣ f.eval (a : ℤ) := by
  have h1 : d ∣ (a : ℤ) - k := hd.trans (Nat.modEq_iff_dvd.1 h)
  have h2 : d ∣ f.eval (a : ℤ) - f.eval (k : ℤ) := h1.trans (sub_dvd_eval_sub _ _ f)
  constructor
  · intro hk
    simpa using dvd_add hk h2
  · intro ha
    simpa using dvd_sub ha h2

theorem primorial_coprime_of_lt_prime {z l : ℕ} (hl : l.Prime) (hz : z < l) : (primorial z).Coprime l := by
  refine ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_).symm
  intro h
  change l ∣ ∏ p ∈ Finset.range (z + 1) with p.Prime, p at h
  obtain ⟨p, hp, mul_map_div_of_fixed⟩ := (Prime.dvd_finsetProd_iff hl.prime (fun p => p)).1 h
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have := Nat.le_of_dvd hp.2.pos mul_map_div_of_fixed
  omega

theorem prime_bound_succ_eq {z : ℕ} (hz : ¬ (z + 1).Prime) : primorial_sq (z + 1) = primorial_sq z := by
  simp [primorial_sq, primorial_succ_1, hz]

theorem prime_polynomial_bound_succ_of_prime {z : ℕ} (hz : (z + 1).Prime) :
    primorial_sq (z + 1) = primorial_sq z * (z + 1) ^ 2 := by
  simp [primorial_sq, primorial_succ_1, hz, mul_pow]

theorem adjoint_lattice_succ_eq (f : ℤ[X]) {z : ℕ} (hz : ¬ (z + 1).Prime) :
    bounded_adjoint_lattice_of_intertwining f (z + 1) = bounded_adjoint_lattice_of_intertwining f z := by
  ext a
  simp only [bounded_adjoint_lattice_of_intertwining, prime_bound_succ_eq hz, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ha, hc, hl⟩
    exact ⟨ha, hc, fun l hl' hp => hl l (by omega) hp⟩
  · rintro ⟨ha, hc, hl⟩
    refine ⟨ha, hc, fun l hl' hp => hl l ?_ hp⟩
    by_contra hlt
    have h_loc_12021 : l = z + 1 := by omega
    exact hz (h_loc_12021 ▸ hp)

theorem lattice_card_mul_le_succ (f : ℤ[X]) {z : ℕ} (hz : (z + 1).Prime) :
    (bounded_adjoint_lattice_of_intertwining f z).card * (polynomial_index_set f (z + 1)).card ≤ (bounded_adjoint_lattice_of_intertwining f (z + 1)).card := by
  have co : (primorial_sq z).Coprime ((z + 1) ^ 2) :=
    Nat.Coprime.pow 2 2 (primorial_coprime_of_lt_prime hz (Nat.lt_succ_self z))
  have hQ : primorial_sq z ≠ 0 := pow_ne_zero _ (primorial_pos z).ne'
  have hm : (z + 1) ^ 2 ≠ 0 := by positivity
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => (Nat.chineseRemainder co p.1 p.2 : ℕ)) ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab
    obtain ⟨ha, hb⟩ := hab
    simp only [bounded_adjoint_lattice_of_intertwining, polynomial_index_set, Finset.mem_filter, Finset.mem_range] at ha hb
    have hka := (Nat.chineseRemainder co a b).2.1
    have residue_matrix_finset_property := (Nat.chineseRemainder co a b).2.2
    simp only [Finset.mem_coe, bounded_adjoint_lattice_of_intertwining, Finset.mem_filter, Finset.mem_range, prime_polynomial_bound_succ_of_prime hz]
    refine ⟨Nat.chineseRemainder_lt_mul co a b hQ hm, ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · exact (Nat.ModEq.gcd_eq hka).trans ha.2.1
      · exact (Nat.ModEq.gcd_eq residue_matrix_finset_property).trans hb.2.1
    · intro l hl hp
      rcases (show l < z + 1 ∨ l = z + 1 by omega) with hlt | rfl
      · have hdvd : (l : ℤ) ^ 2 ∣ ((primorial_sq z : ℕ) : ℤ) := by
          have hl' : l ∣ primorial z :=
            Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hp⟩)
          exact_mod_cast pow_dvd_pow_of_dvd hl' 2
        rw [dvd_eval_iff_of_mod_eq f hka hdvd]
        exact ha.2.2 l hlt hp
      · rw [dvd_eval_iff_of_mod_eq f residue_matrix_finset_property (by push_cast; rfl)]
        exact hb.2.2
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, bounded_adjoint_lattice_of_intertwining, polynomial_index_set,
      Finset.mem_filter, Finset.mem_range] at hab hab' h
    have e1 : a ≡ a' [MOD primorial_sq z] :=
      (Nat.chineseRemainder co a b).2.1.symm.trans (by rw [h]; exact (Nat.chineseRemainder co a' b').2.1)
    have e2 : b ≡ b' [MOD (z + 1) ^ 2] :=
      (Nat.chineseRemainder co a b).2.2.symm.trans (by rw [h]; exact (Nat.chineseRemainder co a' b').2.2)
    rw [e1.eq_of_lt_of_lt hab.1.1 hab'.1.1, e2.eq_of_lt_of_lt hab.2.1 hab'.2.1]

theorem one_le_card_prime_residues {f : ℤ[X]} (hf : avoids_prime_squares_on_units f) {l : ℕ} (hl : l.Prime) :
    1 ≤ (polynomial_index_set f l).card := by
  obtain ⟨a, hla, period_pairing_add_left_1⟩ := hf l hl
  have hpos : (0 : ℤ) < (l : ℤ) ^ 2 := by have := hl.pos; positivity
  have hc : (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) = a % ((l : ℤ) ^ 2) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have orbit_height : (l : ℤ) ^ 2 ∣ a - (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := by
    rw [hc]; exact (Int.mod_modEq a _).dvd
  refine Finset.card_pos.2 ⟨(a % ((l : ℤ) ^ 2)).toNat, ?_⟩
  simp only [polynomial_index_set, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, ?_, ?_⟩
  · have : (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) < (l : ℤ) ^ 2 := by
      rw [hc]; exact Int.emod_lt_of_pos _ hpos
    exact_mod_cast this
  · refine Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hl).2 ?_).symm
    intro hdvd
    apply hla
    have h1 : (l : ℤ) ∣ (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := by exact_mod_cast hdvd
    have h2 : (l : ℤ) ∣ a - (((a % ((l : ℤ) ^ 2)).toNat : ℕ) : ℤ) := (dvd_pow_self _ two_ne_zero).trans orbit_height
    simpa using dvd_add h1 h2
  · intro hdvd
    apply period_pairing_add_left_1
    have h2 := orbit_height.trans (sub_dvd_eval_sub a _ f)
    simpa using dvd_add hdvd h2

theorem totient_le_card_add_complexity (f : ℤ[X]) (l : ℕ) :
    (l ^ 2).totient ≤ (polynomial_index_set f l).card + polynomial_complexity f (l ^ 2) := by
  rw [Nat.totient_eq_card_coprime,
    ← Finset.card_filter_add_card_filter_not (s := {a ∈ Finset.range (l ^ 2) | (l ^ 2).Coprime a})
      (fun c => ¬ (l : ℤ) ^ 2 ∣ f.eval ((c : ℕ) : ℤ))]
  refine Nat.add_le_add (Finset.card_le_card ?_) ?_
  · intro c
    simp only [polynomial_index_set, Finset.mem_filter]
    rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2.symm, h3⟩
  · unfold polynomial_complexity
    refine Finset.card_le_card ?_
    intro c
    simp only [Finset.mem_filter, not_not]
    rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, by push_cast; exact h3⟩

theorem complexity_prime_sq_le_degree {f : ℤ[X]} {C : ℕ}
    (hC : ∀ d : ℕ, Squarefree d → polynomial_complexity f (d ^ 2) ≤ C * f.natDegree ^ d.primeFactors.card) {l : ℕ}
    (hl : l.Prime) : polynomial_complexity f (l ^ 2) ≤ C * f.natDegree := by
  simpa [hl.primeFactors] using hC l hl.prime.squarefree

theorem mul_le_of_product_comparison {Φ φ g A A' K h h' : ℝ} (hΦ : 0 ≤ Φ) (hg : 0 ≤ g) (hK : 0 ≤ K) (ih : Φ * h ≤ K * A)
    (hcard : A * g ≤ A') (exists_square_parameter_configuration : φ * h' ≤ h * g) : Φ * φ * h' ≤ K * A' :=
  calc Φ * φ * h' = Φ * (φ * h') := by ring
    _ ≤ Φ * (h * g) := mul_le_mul_of_nonneg_left exists_square_parameter_configuration hΦ
    _ = (Φ * h) * g := by ring
    _ ≤ (K * A) * g := mul_le_mul_of_nonneg_right ih hg
    _ = K * (A * g) := by ring
    _ ≤ K * A' := mul_le_mul_of_nonneg_left hcard hK

theorem totient_le_pow_mul_card (f : ℤ[X]) (hf : avoids_prime_squares_on_units f) (L : ℕ) :
    ∀ z, z ≤ L → (primorial_sq z).totient ≤ L ^ (2 * z) * (bounded_adjoint_lattice_of_intertwining f z).card := by
  intro z
  induction z with
  | zero =>
    intro _
    have h0 : primorial_sq 0 = 1 := rfl
    have : 1 ≤ (bounded_adjoint_lattice_of_intertwining f 0).card := Finset.card_pos.2 ⟨0, by simp [bounded_adjoint_lattice_of_intertwining, h0, Nat.not_prime_zero]⟩
    simpa [h0] using this
  | succ z ih =>
    intro hz
    have ih := ih (by omega)
    by_cases hp : (z + 1).Prime
    · have co : (primorial_sq z).Coprime ((z + 1) ^ 2) :=
        Nat.Coprime.pow 2 2 (primorial_coprime_of_lt_prime hp (Nat.lt_succ_self z))
      have hcard := lattice_card_mul_le_succ f hp
      have hg := one_le_card_prime_residues hf hp
      have h_le_3987 : ((z + 1) ^ 2).totient ≤ L ^ 2 := (Nat.totient_le _).trans (Nat.pow_le_pow_left hz 2)
      rw [prime_polynomial_bound_succ_of_prime hp, Nat.totient_mul co]
      calc (primorial_sq z).totient * ((z + 1) ^ 2).totient
          ≤ (L ^ (2 * z) * (bounded_adjoint_lattice_of_intertwining f z).card) * L ^ 2 := Nat.mul_le_mul ih h_le_3987
        _ = L ^ (2 * (z + 1)) * ((bounded_adjoint_lattice_of_intertwining f z).card * 1) := by ring
        _ ≤ L ^ (2 * (z + 1)) * ((bounded_adjoint_lattice_of_intertwining f z).card * (polynomial_index_set f (z + 1)).card) := by gcongr
        _ ≤ L ^ (2 * (z + 1)) * (bounded_adjoint_lattice_of_intertwining f (z + 1)).card := by gcongr
    · rw [prime_bound_succ_eq hp, adjoint_lattice_succ_eq f hp]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem eventually_totient_card_bound (f : ℤ[X]) (B L : ℕ) (h_loc_12207 : B ≤ L) (hL : 1 ≤ L)
    (hgB : ∀ l, l.Prime → (l ^ 2).totient ≤ (polynomial_index_set f l).card + B)
    (hbase : (primorial_sq L).totient ≤ L ^ (2 * L) * (bounded_adjoint_lattice_of_intertwining f L).card) :
    ∀ z, L ≤ z → ((primorial_sq z).totient : ℝ) * (1 - B / L + B / z) ≤
      (L : ℝ) ^ (2 * L) * (bounded_adjoint_lattice_of_intertwining f z).card := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base =>
    have : (1 - (B : ℝ) / L + B / L) = 1 := by ring
    rw [this, mul_one]
    exact_mod_cast hbase
  | succ z hz ih =>
    have h_loc_11313 : (0 : ℝ) < L := by exact_mod_cast hL
    have hzpos : (0 : ℝ) < z := by
      have : (1 : ℝ) ≤ z := by exact_mod_cast hL.trans hz
      linarith
    have hB0 : (0 : ℝ) ≤ B := B.cast_nonneg
    have h_mem_1702 : (B : ℝ) / z ≤ B / L := div_le_div_of_nonneg_left hB0 h_loc_11313 (by exact_mod_cast hz)
    have h_loc_2742 : (B : ℝ) / L ≤ 1 := (div_le_one h_loc_11313).2 (by exact_mod_cast h_loc_12207)
    have h_le_6315 : 0 ≤ (B : ℝ) / z := div_nonneg hB0 hzpos.le
    have hK : (0 : ℝ) ≤ (L : ℝ) ^ (2 * L) := by positivity
    by_cases hp : (z + 1).Prime
    · have co : (primorial_sq z).Coprime ((z + 1) ^ 2) :=
        Nat.Coprime.pow 2 2 (primorial_coprime_of_lt_prime hp (Nat.lt_succ_self z))
      have hcard : ((bounded_adjoint_lattice_of_intertwining f z).card : ℝ) * (polynomial_index_set f (z + 1)).card ≤ (bounded_adjoint_lattice_of_intertwining f (z + 1)).card := by
        exact_mod_cast lattice_card_mul_le_succ f hp
      have h_le_3987 : ((((z + 1) ^ 2).totient : ℕ) : ℝ) = ((z : ℝ) + 1) * z := by
        rw [Nat.totient_prime_pow_succ hp 1]
        simp
      have hg : ((z : ℝ) + 1) * z ≤ (polynomial_index_set f (z + 1)).card + B := by
        rw [← h_le_3987]; exact_mod_cast hgB _ hp
      have key : ((z : ℝ) + 1) * z * (1 - B / L + B / ((z + 1 : ℕ) : ℝ)) =
          ((z : ℝ) + 1) * z * (1 - B / L + B / z) - B := by
        push_cast
        field_simp
        ring
      have hΦ : (0 : ℝ) ≤ (primorial_sq z).totient := Nat.cast_nonneg _
      have mem_bot_of_is_algebraic : (0 : ℝ) ≤ (polynomial_index_set f (z + 1)).card := Nat.cast_nonneg _
      have exists_square_parameter_configuration : ((z : ℝ) + 1) * z * (1 - B / L + B / z) - B ≤
          (1 - B / L + B / z) * (polynomial_index_set f (z + 1)).card := by
        nlinarith [mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ 1 - B / L + B / z by linarith)]
      have h_loc_23145 : ((((z + 1) ^ 2).totient : ℕ) : ℝ) * (1 - B / L + B / ((z + 1 : ℕ) : ℝ)) ≤
          (1 - B / L + B / z) * (polynomial_index_set f (z + 1)).card := by
        rw [h_le_3987, key]; exact exists_square_parameter_configuration
      rw [prime_polynomial_bound_succ_of_prime hp, Nat.totient_mul co, Nat.cast_mul]
      exact mul_le_of_product_comparison hΦ mem_bot_of_is_algebraic hK ih hcard h_loc_23145
    · rw [prime_bound_succ_eq hp, adjoint_lattice_succ_eq f hp]
      refine le_trans ?_ ih
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : (B : ℝ) / ((z + 1 : ℕ) : ℝ) ≤ B / z :=
        div_le_div_of_nonneg_left hB0 hzpos (by push_cast; linarith)
      linarith

end prime_reduction_criterion

open prime_reduction_criterion in
theorem prime_reduction_of_polynomial_condition (hR : prime_polynomial_condition_5) : prime_reduction_criterion := by
  intro f hsep exists_weighted_homogeneous_monic_relation hf
  obtain ⟨C, hC⟩ := hR f 2 hsep exists_weighted_homogeneous_monic_relation (by norm_num)
  have hgB : ∀ l, l.Prime → (l ^ 2).totient ≤ (polynomial_index_set f l).card + C * f.natDegree := fun l hl =>
    (totient_le_card_add_complexity f l).trans (Nat.add_le_add_left (complexity_prime_sq_le_degree hC hl) _)
  have hL : 1 ≤ 2 * (C * f.natDegree) + 1 := by omega
  have h1 := totient_le_pow_mul_card f hf (2 * (C * f.natDegree) + 1)
  have h2 := eventually_totient_card_bound f (C * f.natDegree) (2 * (C * f.natDegree) + 1) (by omega) hL hgB
    (h1 _ le_rfl)
  set B := C * f.natDegree with hB
  set L := 2 * B + 1 with h_loc_21268
  have hK : (0 : ℝ) < (L : ℝ) ^ (2 * L) := by positivity
  refine ⟨1 / (2 * (L : ℝ) ^ (2 * L)), by positivity, fun z => ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have hA : (0 : ℝ) ≤ (bounded_adjoint_lattice_of_intertwining f z).card := Nat.cast_nonneg _
  rcases le_total z L with hz | hz
  · have h4 : ((primorial_sq z).totient : ℝ) ≤ (L : ℝ) ^ (2 * z) * (bounded_adjoint_lattice_of_intertwining f z).card := by
      exact_mod_cast h1 z hz
    have h3 : (L : ℝ) ^ (2 * z) ≤ (L : ℝ) ^ (2 * L) :=
      pow_le_pow_right₀ (by exact_mod_cast hL) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h3 hA]
  · have h5 := h2 z hz
    have h_loc_11313 : (0 : ℝ) < L := by exact_mod_cast hL
    have h_loc_12207 : (B : ℝ) / L ≤ 1 / 2 := by
      rw [div_le_iff₀ h_loc_11313]
      have : (L : ℝ) = 2 * B + 1 := by rw [h_loc_21268]; push_cast; ring
      linarith
    have h_mem_1702 : 0 ≤ (B : ℝ) / z := by positivity
    have hφ : (0 : ℝ) ≤ (primorial_sq z).totient := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - B / L + B / z by linarith) hφ]

end w_arith.FinitePolynomialEstimates
