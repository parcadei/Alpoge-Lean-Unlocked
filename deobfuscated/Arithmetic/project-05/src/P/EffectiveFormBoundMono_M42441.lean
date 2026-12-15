module
public import P.PoleBoundData_M68380
public import P.AlgOfSizeMono_M23530
public import P.ValEqHomOfMem_M13073
public import P.SpecializationMul_M79985

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound
  bombieri_lang_height_condition_4

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded_1 g p)
    (hg : g ≤ g') : Bounded_1 g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, he⟩

private theorem transfer_of_surjective_reindexing {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem place_aeval {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {σ : Type} (ξ : σ → K)
    (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_mem_1825 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_1825 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_1825 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_1825 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_1825) = fun i => z.val (ξ i) := funext fun i => (transfer_of_surjective_reindexing z (hξ i)).symm
  rw [transfer_of_surjective_reindexing z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

private theorem ne_zero_of_jacobian_ne_zero {P : Pair} {t : ℕ} {u : Fin t → P.K}
    {I : Fin P.n → Fin t} (h : P.der_117 (u ∘ I) ≠ 0) (l : Fin P.n) : u (I l) ≠ 0 := by
  intro h0
  apply h
  unfold Pair.der_117
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  simp [h0]

private theorem iSup_eq_of_maximal {ι : Type} [Finite ι] [Nonempty ι] (v : ι → ℝ) (b : ι)
    (hb : ∀ b', v b' ≤ v b) : ⨆ b', v b' = v b :=
  le_antisymm (ciSup_le hb) (le_ciSup (Finite.bddAbove_range v) b)

theorem bombieri_lang_height_condition_holds_2 : bombieri_lang_height_condition_4 := by
  classical
  intro G G' hL hS hC h_mem_1980 g P T m k N f hf hD h_le_6850 h_le_5518
  obtain ⟨t, ht, u, hu, hF⟩ := h_le_5518
  have hG := hL.1
  have hP := h_le_6850.1
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  have log_height_le_of_size_bound : Sized_1 P T (G^[8] g) m k u f := sized_of_quotients hG hS hD h_le_6850 ht hu
  obtain ⟨j₀, degree_budget⟩ := P.proper
  have hn : P.n ≤ g := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    have h3 := j₀.pos
    omega
  let e := (Fintype.equivFin {I : Fin P.n → Fin t // P.der_117 (u ∘ I) ≠ 0}).symm
  have hcard : Fintype.card {I : Fin P.n → Fin t // P.der_117 (u ∘ I) ≠ 0} ≤ t ^ P.n := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  obtain ⟨hnR, h_le_5658, h_le_422, h_le_5052, -⟩ := growth_iterates_le_majorant hL hn ht hcard
  have hτ : Fintype.card (indexed_field_of_independent_coordinates P T hind).τ ≤ G (G^[8] g) := by
    change Fintype.card (Fin P.n) ≤ _
    have := log_height_le_of_size_bound.card
    rw [Fintype.card_fin]
    omega
  obtain ⟨hfin, h_loc_15751⟩ := hC (indexed_field_of_independent_coordinates P T hind) (G (G^[8] g)) hτ
  change {c : P.K | Alg_102 (G (G^[8] g)) (P.x ∘ T) c}.Finite at hfin
  change {c : P.K | Alg_102 (G (G^[8] g)) (P.x ∘ T) c}.ncard ≤ G (G (G^[8] g)) at h_loc_15751
  refine ⟨_, (G (G^[8] g)).factorial, fun a => u ∘ (e a).1, hfin.toFinset, hnR, ⟨?_, ?_⟩,
    fun i => hfin.mem_toFinset.2 (alg_111 (log_height_le_of_size_bound.sec i).1 h_le_5052), Nat.factorial_pos _,
    fun a i => hu _, fun a => (e a).2, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_loc_15751.trans h_le_5658
  · intro c hc
    exact alg_111 (hfin.mem_toFinset.1 hc) h_le_422
  intro F _ _ z h𝒢
  have hz : point_complexity_bound (G (G^[8] g)) (P.x ∘ T) z := fun c hc => h𝒢 c (hfin.mem_toFinset.2 hc)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => mem_of_algebraic_size z hG hz (log_height_le_of_size_bound.coord b).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact ⟨i, hi⟩
  have height_cons_one_le_sum := (val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.sec i₀).1 (log_height_le_of_size_bound.sec i₀).2 hi₀).2
  have hS : (G (G^[8] g)) ≤ (G (G^[8] g)).factorial := Nat.self_le_factorial _
  have hinf : ∀ w : InfinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.der_117 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, w (z.val (f i)) ≤ ((G (G^[8] g)).factorial : ℝ) *
        (w (z.val (P.x b)) ^ k * w (z.val (P.der_117 (u ∘ I))) ^ m) := by
    intro w
    obtain ⟨b, I, hI, hb, noe_100⟩ := height_transfer_of_analytic_frame hG h_mem_1980 hind hF log_height_le_of_size_bound z hz w.1
    refine ⟨b, I, hI, hb, fun i => ?_⟩
    obtain ⟨N', h_loc_17238, -, hN'⟩ := noe_100 i
    exact le_mul_of_place_bound w hS h_loc_17238
      (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _)) hN'
  have hfp : ∀ w : FinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.der_117 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      (∀ i, w (((G (G^[8] g)).factorial : ℕ) : F) * w (z.val (f i)) ≤
        w (z.val (P.x b)) ^ k * w (z.val (P.der_117 (u ∘ I))) ^ m) ∧
      (w (((G (G^[8] g)).factorial : ℕ) : F) = 1 → ¬ AffineRatioCover.finite_place_point_condition_1 P (fun b => z.val (P.x b)) w →
        ∀ l, w (z.val (u (I l))) = 1) := by
    intro w
    by_cases h :
      w (((G (G^[8] g)).factorial : ℕ) : F) = 1 ∧ ¬ AffineRatioCover.finite_place_point_condition_1 P (fun b => z.val (P.x b)) w
    · obtain ⟨b, I, hI, hb, hU, noe_100⟩ := height_transfer_of_prime_power_window hG h_mem_1980 hind hF log_height_le_of_size_bound z hz w
        (fun N' h0 h1 => place_nat_eq_one_of_factorial w h.1 h0 h1) h.2
      exact ⟨b, I, hI, hb, fun i => by rw [h.1, one_mul]; exact noe_100 i, fun _ _ => hU⟩
    · obtain ⟨b, I, hI, hb, noe_100⟩ := height_transfer_of_analytic_frame hG h_mem_1980 hind hF log_height_le_of_size_bound z hz w.1
      refine ⟨b, I, hI, hb, fun i => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨N', h_loc_17238, h_loc_11316, hN'⟩ := noe_100 i
      exact factorial_mul_le_of_place_bound w h_loc_17238 h_loc_11316 (w.1.nonneg _) hN'
  choose joint_relation_ideal II hJI h_loc_14671 hI using hinf
  choose bind_map_algebra_map polynomial_function_algebra h_mem_1851 hbF h_ne_zero_193 h_loc_18499 using hfp
  refine ⟨fun h => height_cons_one_le_sum (by simpa using congrFun h i₀),
    fun a => (val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.jac (e a).1 (e a).1).1 (log_height_le_of_size_bound.jac (e a).1 (e a).1).2.1
      (e a).2).2,
    fun a i => (val_inv_and_ne_zero z hG hz (log_height_le_of_size_bound.unit _).1 (log_height_le_of_size_bound.unit _).2
      (ne_zero_of_jacobian_ne_zero (e a).2 i)).2, ⟨j₀, ?_⟩,
    fun _ w => e.symm ⟨II w, hJI w⟩, fun _ w => e.symm ⟨polynomial_function_algebra w, h_mem_1851 w⟩, ⟨?_, ?_, ?_⟩⟩
  · have complex_function_pairing := log_height_le_of_size_bound.form j₀ 0
    have h0 : aeval (fun i => P.x i / P.x 0) (P.g j₀) = aeval P.x (P.g j₀) := by simp [P.x_zero]
    rw [h0] at complex_function_pairing
    rw [← place_aeval z P.x hxA (P.g j₀)]
    exact (val_inv_and_ne_zero z hG hz complex_function_pairing.1 complex_function_pairing.2 degree_budget).2
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (joint_relation_ideal w))) := iSup_eq_of_maximal _ _ (h_loc_14671 w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup, mul_assoc]
    exact hI w i
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (bind_map_algebra_map w))) := iSup_eq_of_maximal _ _ (hbF w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup]
    exact h_ne_zero_193 w i
  · intro w hR hM l i
    simp only [Equiv.apply_symm_apply, Function.comp_apply]
    exact h_loc_18499 w hR hM i

end w_arith.NumberFieldProjectiveHeights
