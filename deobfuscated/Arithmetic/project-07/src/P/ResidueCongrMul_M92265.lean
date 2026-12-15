module
public import P.ReducedPeriodEntry_M52602
public import P.HeightMulLe_M99787

@[expose] public section

noncomputable section

namespace Corollaries_1.Curves_1

open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset

namespace lift_preserves_field_condition

section h_arg_6033

variable {R F : Type} [Field R] [Field F] (z : FieldValuedPoint R F)

private theorem val_eq_hom_of_mem {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem residue_congr_mul {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_sub_1 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, val_eq_hom_of_mem z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem point_val_prod {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∏ i ∈ s, f i ∈ z.A ∧ z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨z.A.one_mem, val_100 z⟩
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hA, wed_100⟩ := ih h'
    have period_pairing_add_left_1 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨z.A.mul_mem period_pairing_add_left_1 hA, by rw [residue_congr_mul z period_pairing_add_left_1 hA, wed_100]⟩

private theorem det_nonzero_after_specialization {a : R} (ha : a ∈ z.A) (h0 : z.val a ≠ 0) (hinv : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, place_val_zero])
  have h1 := residue_congr_mul z ha hinv
  rw [mul_inv_cancel₀ ha0, val_100] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

end h_arg_6033

section Bounds

variable {G : ℕ → ℕ}

private theorem le_of_prime_power_window (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem four_le_prime_power_window (hG : Num_100 G) (b : ℕ) : 4 ≤ G b := by
  have h : (2 : ℕ) ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact (by norm_num : 4 = 2 ^ 2) ▸ h.trans (hG.2 b)

private theorem maj_100 (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact le_of_prime_power_window hG _)

private theorem hundred_mul_le_prime_power_window (hG : Num_100 G) {y : ℕ} (hy : 4 ≤ y) : 100 * y ≤ G y := by
  have h1 : 6 ^ 3 ≤ (y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (y + 2) ^ 4 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 100 * y ≤ (y + 2) * (y + 2) ^ 3 := by nlinarith
    _ = (y + 2) ^ 4 := by ring
    _ ≤ _ := h2
    _ ≤ G y := hG.2 y

private theorem weighted_sum_le_second_iterate (hG : Num_100 G) {b a₁ a₂ a₃ a₄ : ℕ} (h₁ : a₁ ≤ G b) (h₂ : a₂ ≤ G b)
    (h₃ : a₃ ≤ G b) (h₄ : a₄ ≤ G b) : 16 * a₁ + 16 * a₂ + a₃ + a₄ + 64 ≤ G^[2] b := by
  have h4 := four_le_prime_power_window hG b
  have h := hundred_mul_le_prime_power_window hG h4
  rw [show G^[2] b = G (G b) from rfl]
  omega

end Bounds

private theorem submodule_limit_model_mono_1 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

private theorem nonempty_germ_embedding {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {𝓑 : Med_100 k K}
    {ι : Type} [DecidableEq ι] (ring_hom_ext_of_surjective_mod : invariant_set_absolute_valuation_condition) (hK : IsCurveFunctionField k K) (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)) :
    Nonempty (GermEmbedding P) := by
  obtain ⟨E, _, _, _, _, y, -, hadj, hind, has_deriv_at_radial_eval⟩ := ring_hom_ext_of_surjective_mod k K P.L hK
  choose D h_loc_1476 hlo_117 using fun j => has_deriv_at_radial_eval (P.pd j) 0
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  exact ⟨{ E := E, y := y, independent := hind, adjoin_eq := hadj, pd := D, pd_algebra_map := h_loc_1476
           partial_y_eq_zero := fun j f => by simp [hlo_117] }⟩

end lift_preserves_field_condition

open lift_preserves_field_condition in
theorem lift_preserves_field_condition_holds : lift_preserves_field_condition := by
  intro uniform_number_field_tuple_estimate h_loc_8750 h_arg_12723 h_arg_5386 h_loc_13446 h_arg_2846 h_loc_14038 h_arg_4601 hPow h_arg_3459 h_loc_15349 h_arg_3723 h_loc_146 h_arg_14144 h_loc_18205 h_loc_23042 h_arg_2418 h_arg_1151
    h_arg_7081 h_arg_1006 G G' h_le_8207 h_arg_10846 h_arg_10484 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hz
  have hG := h_le_8207.1
  obtain ⟨Γ, hcard, hrep, hΓ, hm⟩ := h_arg_5386 G hG F K 𝓑 P₀ y g H q hS hPl hN
  have hGG' : ∀ b, G b ≤ G' b := fun b => (maj_100 hG (by norm_num : 1 ≤ 99) b).trans (h_le_8207.2 b)
  have hH : 0 ≤ H := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Corollaries_1.ht_nonneg_of_number_field _).trans
    hS.height_le
  have differential_eq : G (G g) ≤ G' g := (maj_100 hG (by norm_num : 2 ≤ 99) g).trans (h_le_8207.2 g)
  refine ⟨Γ, hcard.trans (hGG' g), fun f hf => submodule_limit_model_mono_1 (hrep f hf) differential_eq
    (mul_le_mul_of_nonneg_right (by exact_mod_cast differential_eq) (by linarith)), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  have even_theta_relations_of_arithmetic_data : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hdi_100 : ∀ j l, 𝓑.dual l ∈ (q j).1 := fun j l => ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    show 𝓑.t ^ (b.2 : ℕ) * 𝓑.dual b.1 ∈ (q j).1 from mul_mem (pow_mem (even_theta_relations_of_arithmetic_data j) _) (hdi_100 j _)
  have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a => (hT.deriv i _ (hΓ.2.2.1 a)).1
  obtain ⟨P'⟩ := hPow F K hS.has_100 𝓑.D (𝓑.sta_100 ⊕ M)
  obtain ⟨z', hz'⟩ := h_loc_15349 F K 𝓑.D (𝓑.sta_100 ⊕ M) P' (Sum.elim q x) (by
    rintro (j | i) f hf
    · exact (hPl j).1 f hf
    · exact hx i f hf)
  obtain ⟨-, com_102⟩ := h_arg_12723 F K 𝓑 q M x P z P' z' h_arg_3459 (fun j => (hPl j).1) hN hsq hsx hz hz' e D β
  obtain ⟨S', hS'⟩ := h_loc_8750 P'.L F M L S z' fun j _ => by
    have h := hz'.const ((j : F)⁻¹)
    rw [map_inv₀, map_natCast] at h
    exact h
  obtain ⟨Y⟩ := nonempty_germ_embedding (𝓑 := 𝓑) h_arg_3723 hS.has_100 P'
  obtain ⟨𝒪⟩ := h_loc_146 F K 𝓑 M P' Y
  obtain ⟨Φ, hΦ⟩ := h_arg_2846 F K 𝓑 M P' Y e
  obtain ⟨Φ₀, h_mem_2415⟩ := h_arg_2846 F K 𝓑 M P' Y 0
  obtain ⟨i₀⟩ := ‹Nonempty M›
  have hconst : ∀ c : F, per_100 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv i₀ _ hf).2 0 (Nat.zero_le _)
    obtain ⟨-, wed_100⟩ := hz'.mem (.inr i₀) _ (hT.deriv i₀ _ hf).1
    change z'.val _ = value_1 (x i₀) _ at wed_100
    rw [AlgHom.commutes, (hz'.const c).2] at wed_100
    rw [Function.iterate_zero, id, ← wed_100] at h
    simpa using h
  have h_loc_3722 : ∀ e' : ℕ, exists_local_derivation P' e' ∈ z'.A ∧
      z'.val (exists_local_derivation P' e') = ∏ j, ((e' : F) - value_1 (q j) 𝓑.t) := by
    intro e'
    have hmem : ∀ j ∈ (univ : Finset 𝓑.sta_100), (e' : P'.L) - P'.x (.inl j) 𝓑.t ∈ z'.A ∧
        z'.val ((e' : P'.L) - P'.x (.inl j) 𝓑.t) = (e' : F) - value_1 (q j) 𝓑.t := by
      intro j _
      have hc := hz'.const (e' : F)
      rw [map_natCast] at hc
      obtain ⟨hA, wed_100⟩ := hz'.mem (.inl j) 𝓑.t (even_theta_relations_of_arithmetic_data j)
      exact ⟨z'.A.sub_mem hc.1 hA, by rw [val_sub_1 z' hc.1 hA, hc.2, wed_100]; rfl⟩
    obtain ⟨hA, wed_100⟩ := point_val_prod z' univ _ fun j hj => (hmem j hj).1
    refine ⟨hA, ?_⟩
    rw [exists_local_derivation, wed_100]
    exact Finset.prod_congr rfl fun j hj => (hmem j hj).2
  have hnz : ∀ e' ≤ Fintype.card 𝓑.sta_100, ∏ j, ((e' : F) - value_1 (q j) 𝓑.t) ≠ 0 := fun e' lie_bracket_eq_zero_of_ne =>
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hN.2.1 j e' lie_bracket_eq_zero_of_ne).symm
  have h_loc_12721 : ∀ e₁ ≤ Fintype.card 𝓑.sta_100, ∀ e₂ ≤ Fintype.card 𝓑.sta_100,
      exists_local_derivation P' e₁ / exists_local_derivation P' e₂ ∈ S'.V 0 2 (16 * (𝓑.m + Fintype.card 𝓑.sta_100 + 4)) := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨hA₁, hv₁⟩ := h_loc_3722 e₁
    obtain ⟨hA₂, hv₂⟩ := h_loc_3722 e₂
    have h0 : z'.val (exists_local_derivation P' e₂) ≠ 0 := by rw [hv₂]; exact hnz e₂ he₂
    have hinv := hz'.inv _ hA₂ h0
    rw [hS', div_eq_mul_inv]
    refine ⟨z'.A.mul_mem hA₁ hinv, ?_⟩
    rw [residue_congr_mul z' hA₁ hinv, det_nonzero_after_specialization z' hA₂ h0 hinv, hv₁, hv₂]
    have h := (S.mul_mem _ _ _ _ _ _ _ _ (hconst _ (Or.inr (Or.inr ⟨e₁, he₁, Or.inr (Or.inl rfl)⟩)))
      (hconst _ (Or.inr (Or.inr ⟨e₂, he₂, Or.inr (Or.inr rfl)⟩))))
    exact S.mono 0 2 2 0 _ le_rfl (Nat.zero_le _) (by simpa [one_add_one_eq_two] using h)
  have ht : 𝓑.t ∈ Γ := hΓ.1
  have hdiff : ∀ i (e' : ℕ), e' ≤ Fintype.card 𝓑.sta_100 →
      (P'.x (.inr i) 𝓑.t - (e' : P'.L))⁻¹ ∈ S'.V (Pi.single i 1) 0 0 := by
    intro i e' lie_bracket_eq_zero_of_ne
    obtain ⟨eva_108, h_loc_18029⟩ := hT.diff i (e' : F) (Or.inr (Or.inr ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩))
    obtain ⟨hxA, hxv⟩ := hz'.mem (.inr i) 𝓑.t (hT.deriv i _ ht).1
    change z'.val _ = value_1 (x i) 𝓑.t at hxv
    have hc := hz'.const (e' : F)
    rw [map_natCast] at hc
    have h_le_5357 := z'.A.sub_mem hxA hc.1
    have huv : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) = value_1 (x i) 𝓑.t - e' := by
      rw [val_sub_1 z' hxA hc.1, hxv, hc.2]
    have h0 : z'.val (P'.x (.inr i) 𝓑.t - (e' : P'.L)) ≠ 0 := by rw [huv]; exact sub_ne_zero.2 eva_108
    have hinv := hz'.inv _ h_le_5357 h0
    rw [hS']
    exact ⟨hinv, by rw [det_nonzero_after_specialization z' h_le_5357 h0 hinv, huv]; exact h_loc_18029⟩
  set c := 16 * (𝓑.m + Fintype.card 𝓑.sta_100 + 4) with hc
  have hcoeff : ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.indexed_field_coefficient l n i) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j)) := by
    intro l n i j hnj
    have h := h_loc_13446 uniform_number_field_tuple_estimate h_arg_1151 F K 𝓑 y H q Γ M x L S P' z' Y 𝒪 hPl hN hΓ hx hz' hT l n i j hnj
    rw [hS']
    exact ⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩
  have h_loc_21243 : ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) a b ∈
      S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.exists_local_integral_matrix (Y.coordinate_pow_mem_of_homogeneous_system l n) a b ∈ S'.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) := by
    intro l n a b hn
    have h := h_loc_14038 uniform_number_field_tuple_estimate h_arg_1151 F K 𝓑 y H q Γ M x L S P' z' Y e Φ hPl hN hΓ hx hz' hT he hΦ l n a b hn
    have h₀ := h_loc_14038 uniform_number_field_tuple_estimate h_arg_1151 F K 𝓑 y H q Γ M x L S P' z' Y 0 Φ₀ hPl hN hΓ hx hz' hT (Nat.zero_le _) h_mem_2415 l n a b hn
    rw [hS', hS']
    exact ⟨⟨h.1, by convert h.2 using 2; rw [hc]; ring⟩, ⟨h₀.1, by convert h₀.2 using 2; rw [hc]; ring⟩⟩
  have h_integrable_83 : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  have analytic_norm_bound_eq : G^[2] (Fintype.card M + 𝓑.m + k) ≤ D := by
    have h₁ : Fintype.card M + 𝓑.m + k ≤ G^[2] (g + k) := by
      have := weighted_sum_le_second_iterate hG (b := g + k) (a₁ := 0) (a₂ := 0) (a₃ := Fintype.card M + k) (a₄ := 𝓑.m)
        (Nat.zero_le _) (Nat.zero_le _) ((by omega : Fintype.card M + k ≤ g + k).trans (le_of_prime_power_window hG _))
        (hm.trans (hG.1 (by omega)))
      omega
    calc G^[2] (Fintype.card M + 𝓑.m + k) ≤ G^[2] (G^[2] (g + k)) := (hG.1.iterate 2) h₁
      _ = G^[4] (g + k) := by rw [← Function.iterate_add_apply]
      _ ≤ G^[99] (g + k) := maj_100 hG (by norm_num) _
      _ ≤ G' (g + k) := h_le_8207.2 _
      _ ≤ D := hD
  have key := h_arg_4601 G hG h_arg_10484 h_arg_1006 h_arg_1151 h_arg_7081 h_loc_18205 h_loc_23042 h_arg_2418 F K 𝓑 M P' Y 𝒪 e Φ Φ₀ c k D L S' analytic_norm_bound_eq hL
    hcoeff h_loc_21243 (fun i => ⟨hdiff i e he, by simpa using hdiff i 0 (Nat.zero_le _)⟩)
    (h_loc_12721 e he 0 (Nat.zero_le _)) (h_loc_12721 0 (Nat.zero_le _) e he) β
  rw [hS'] at key
  rw [← com_102]
  refine S.mono _ _ _ _ _ le_rfl ?_ key.2
  have h₁ : c + Fintype.card M + 𝓑.m + D ≤ G^[2] (g + D) := by
    have := weighted_sum_le_second_iterate hG (b := g + D) (a₁ := 𝓑.m) (a₂ := Fintype.card 𝓑.sta_100)
      (a₃ := Fintype.card M + D) (a₄ := 𝓑.m) (hm.trans (hG.1 (by omega)))
      ((h_integrable_83.trans (by omega : g ≤ g + D)).trans (le_of_prime_power_window hG _))
      ((by omega : Fintype.card M + D ≤ g + D).trans (le_of_prime_power_window hG _)) (hm.trans (hG.1 (by omega)))
    rw [hc]
    omega
  calc G^[3] (c + Fintype.card M + 𝓑.m + D) ≤ G^[3] (G^[2] (g + D)) := (hG.1.iterate 3) h₁
    _ = G^[5] (g + D) := by rw [← Function.iterate_add_apply]
    _ ≤ G^[99] (g + D) := maj_100 hG (by norm_num) _
    _ ≤ G' (g + D) := h_le_8207.2 _

end Corollaries_1.Curves_1
