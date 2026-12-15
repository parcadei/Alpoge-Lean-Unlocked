module
public import P.PeriodTranslationFormula_M11785

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace theta_lattice_bounds
open theta_fixed_field_criterion

variable {g : ℕ}

def exists_valuation_extension_adjoin (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ := fun j => (n j : ℚ) / M

def exists_multiple_of_eigenvalue_mem (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : IterateUpperBound g M := fun j => (n j : ZMod (M ^ 2))

theorem dual_coordinate_add (l q q' : Fin g ⊕ Fin g → ℚ) : conjugate_dual_list_criterion l (q + q') = conjugate_dual_list_criterion l q + conjugate_dual_list_criterion l q' := by
  unfold conjugate_dual_list_criterion
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem dual_pairing_neg_right (l q : Fin g ⊕ Fin g → ℚ) : conjugate_dual_list_criterion l (-q) = -conjugate_dual_list_criterion l q := by
  unfold conjugate_dual_list_criterion
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

def period_lattice_preimage (M : ℕ) (P : AddSubgroup (Fin g ⊕ Fin g → ℚ)) : AddSubgroup (IterateUpperBound g M) where
  carrier := {a | ∃ n, exists_multiple_of_eigenvalue_mem M n = a ∧ exists_valuation_extension_adjoin M n ∈ P}
  zero_mem' := ⟨0, by funext j; simp [exists_multiple_of_eigenvalue_mem], by convert P.zero_mem using 1; funext j; simp [exists_valuation_extension_adjoin]⟩
  add_mem' := by
    rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
    exact ⟨n + n', by funext j; simp [exists_multiple_of_eigenvalue_mem], by convert P.add_mem hn hn' using 1; funext j; simp [exists_valuation_extension_adjoin, add_div]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl, hn⟩
    exact ⟨-n, by funext j; simp [exists_multiple_of_eigenvalue_mem], by convert P.neg_mem hn using 1; funext j; simp [exists_valuation_extension_adjoin, neg_div]⟩

theorem residue_lifts_differ_by_multiple {M : ℕ} (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : exists_multiple_of_eigenvalue_mem M n = exists_multiple_of_eigenvalue_mem M n') :
    ∃ k : Fin g ⊕ Fin g → ℤ, exists_valuation_extension_adjoin M n = exists_valuation_extension_adjoin M n' + fun j => (M : ℚ) * k j := by
  have hk : ∀ j, ∃ k : ℤ, n j = n' j + (M : ℤ) ^ 2 * k := fun j => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n' j) (n j) (M ^ 2)).1 (congrFun h j).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hk
  have first_period_eq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨k, funext fun j => ?_⟩
  simp only [exists_valuation_extension_adjoin, Pi.add_apply]
  rw [hk j]
  push_cast
  field_simp

theorem mem_lift_iff_1 {M : ℕ} (hM : 0 < M) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) {n : Fin g ⊕ Fin g → ℤ} :
    exists_multiple_of_eigenvalue_mem M n ∈ period_lattice_preimage M P ↔ exists_valuation_extension_adjoin M n ∈ P := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨n', h, hn'⟩
  obtain ⟨k, hk⟩ := residue_lifts_differ_by_multiple hM h.symm
  rw [hk]
  exact P.add_mem hn' (hP k)

theorem torsion_subgroup_reduction {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) (hden : ∀ q ∈ P, ∃ n, q = exists_valuation_extension_adjoin M n)
    (Q : (Fin g → ℂ) → Prop) (hQ : ∀ z, Q z ↔ ∃ q ∈ P, z = eve_101 τ q) : is_etale_polynomial_presentation τ M Q (period_lattice_preimage M P) := by
  intro z
  rw [hQ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, rfl⟩ := hden q hq
    exact ⟨n, rfl, (mem_lift_iff_1 hM hP).2 hq⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨exists_valuation_extension_adjoin M n, (mem_lift_iff_1 hM hP).1 hn, rfl⟩

def rational_period_hom (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g ⊕ Fin g → ℚ) →+ (Fin g → ℂ) := AddMonoidHom.mk' (eve_101 τ) (period_translation_formula τ)

public theorem modular_matrix_criterion : core_condition_omega := by
  intro h_loc_6248 _ g M hM τ hEven hτ E _ _ x hx Θ Λ hT h_le_4055 h_loc_14853
  obtain ⟨-, -, -, -, hinj, -⟩ := h_loc_6248 g M hM τ hEven hτ
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have first_period_eq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let h_loc_15079 : AddSubgroup (Fin g ⊕ Fin g → ℚ) := Λ.comap (rational_period_hom τ)
  have hint : ∀ q ∈ h_loc_15079, ∃ k : Fin g ⊕ Fin g → ℤ, q = fun j => (k j : ℚ) := by
    intro q hq
    obtain ⟨k, hk⟩ := h_le_4055 _ hq
    refine ⟨k, hinj ?_⟩
    change eve_101 τ q = _ at hk
    rw [hk]
    congr 1
    funext j
    simp
  have h_loc_1246 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ h_loc_15079 := fun k => h_loc_14853 _ ⟨k, rfl⟩
  let PD : AddSubgroup (Fin g ⊕ Fin g → ℚ) :=
    { carrier := {q | ∀ l ∈ h_loc_15079, ∃ k : ℤ, conjugate_dual_list_criterion l q = k}
      zero_mem' := fun l _ => ⟨0, by simp [conjugate_dual_list_criterion]⟩
      add_mem' := fun {q q'} hq hq' l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        obtain ⟨k', hk'⟩ := hq' l hl
        exact ⟨k + k', by rw [dual_coordinate_add, hk, hk']; push_cast; ring⟩
      neg_mem' := fun {q} hq l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        exact ⟨-k, by rw [dual_pairing_neg_right, hk]; push_cast; ring⟩ }
  have h_loc_3533 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ PD := by
    intro k l hl
    obtain ⟨l', rfl⟩ := hint l hl
    exact ⟨∑ i, (l' (.inl i) * (M * k (.inr i)) - l' (.inr i) * (M * k (.inl i))), by simp [conjugate_dual_list_criterion]⟩
  have h_exists_131 : ∀ q ∈ h_loc_15079, ∃ n, q = exists_valuation_extension_adjoin M n := by
    intro q hq
    obtain ⟨k, rfl⟩ := hint q hq
    exact ⟨fun j => M * k j, funext fun j => by simp [exists_valuation_extension_adjoin]; field_simp⟩
  have h_exists_19 : ∀ q ∈ PD, ∃ n, q = exists_valuation_extension_adjoin M n := by
    intro q hq
    have hc : ∀ j, ∃ c : ℤ, (M : ℚ) * q j = c := by
      intro j
      cases j with
      | inl i =>
        obtain ⟨k, hk⟩ := hq _ (h_loc_1246 (Pi.single (Sum.inr i) 1))
        have e : conjugate_dual_list_criterion (fun j => (M : ℚ) * ((Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            -((M : ℚ) * q (Sum.inl i)) := by
          simp [conjugate_dual_list_criterion, Pi.single_apply]
        exact ⟨-k, by push_cast; linarith⟩
      | inr i =>
        obtain ⟨k, hk⟩ := hq _ (h_loc_1246 (Pi.single (Sum.inl i) 1))
        have e : conjugate_dual_list_criterion (fun j => (M : ℚ) * ((Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            (M : ℚ) * q (Sum.inr i) := by
          simp [conjugate_dual_list_criterion, Pi.single_apply]
        exact ⟨k, by linarith⟩
    choose c hc using hc
    exact ⟨c, funext fun j => by simp only [exists_valuation_extension_adjoin]; rw [← hc j]; field_simp⟩
  refine ⟨period_lattice_preimage M h_loc_15079, period_lattice_preimage M PD, ⟨?_, ?_⟩, torsion_subgroup_reduction hM τ h_loc_1246 h_exists_131 _ ?_,
    torsion_subgroup_reduction hM τ h_loc_3533 h_exists_19 _ ?_⟩
  · rintro a ⟨n, rfl, hn⟩
    obtain ⟨n', h1, h2⟩ := (hT.periods (eve_101 τ (exists_valuation_extension_adjoin M n))).1 (h_le_4055 _ hn)
    have hnn : n = n' := by
      funext j
      have h3 := congrFun (hinj h1) j
      simp only [exists_valuation_extension_adjoin] at h3
      rw [div_left_inj' first_period_eq] at h3
      exact_mod_cast h3
    subst hnn
    exact h2
  · intro m
    obtain ⟨n, rfl⟩ : ∃ n, exists_multiple_of_eigenvalue_mem M n = m := ⟨characteristic_vector m, characteristic_vector_cast m⟩
    rw [mem_lift_iff_1 hM h_loc_3533]
    constructor
    · rintro hD a ⟨nonarchimedean_sum_le_one_mul, rfl, hna⟩
      obtain ⟨l, hl⟩ := hint _ hna
      have h_loc_20905 : nonarchimedean_sum_le_one_mul = fun j => (M : ℤ) * l j := by
        funext j
        have h3 := congrFun hl j
        simp only [exists_valuation_extension_adjoin] at h3
        rw [div_eq_iff first_period_eq] at h3
        have h4 : (nonarchimedean_sum_le_one_mul j : ℚ) = M * l j := by rw [h3]; ring
        exact_mod_cast h4
      subst h_loc_20905
      obtain ⟨k, hk⟩ := hD _ (hl ▸ hna)
      exact (hT.pair l n).2 ⟨k, hk⟩
    · intro hfix q hq
      obtain ⟨l, rfl⟩ := hint q hq
      have haG : exists_multiple_of_eigenvalue_mem M (fun j => (M : ℤ) * l j) ∈ period_lattice_preimage M h_loc_15079 :=
        ⟨_, rfl, by convert hq using 1; funext j; simp [exists_valuation_extension_adjoin]; field_simp⟩
      exact (hT.pair l n).1 (hfix _ haG)
  · intro z
    show z ∈ Λ ↔ _
    refine ⟨fun hz => ?_, fun ⟨q, hq, h_loc_22856⟩ => h_loc_22856 ▸ hq⟩
    obtain ⟨k, hk⟩ := h_le_4055 z hz
    exact ⟨_, show eve_101 τ _ ∈ Λ from hk ▸ hz, hk⟩
  · intro z
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h2, h1⟩ => ⟨q, h1, h2⟩⟩

end theta_lattice_bounds
end w_arith.AbelianHeights_1.Dual
