import P.ModelLiftingPrinciples_M45104
import P.DifferentialFieldConditionHolds_M58234

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1 (FixedPairDecomposition laurent_series_condition)
open ArithmeticProducts (alg_hom_eq_of_separable_pow laurent_subalgebra_condition QuadraticAlgebraPresentation homogeneous_system_of_integral_extension shift specialization_monic nat_degree_monic_specialization)

private lemma coe_laurent_subalgebra_smul {R : Type} [CommRing R] (S : Subalgebra R R⸨X⸩) (r : R) (y : S) :
    ((r • y : S) : R⸨X⸩) = r • (y : R⸨X⸩) := by
  ext n
  simp [Algebra.smul_def, HahnSeries.algebraMap_apply']

private lemma value_shift (pl : ResidueMetricCompatibility) {R : Type} [CommRing R] {g m : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing)
    {p : ℕ → R} (hp : DifferentialGenericPoint C p) (a : Fin m → R) : value_1 p (shift C m a) = p m + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C m a = ((⟨C.f m, hmem m⟩ + ∑ j, a j • ⟨C.f j, hmem j⟩ : C.ring) : R⸨X⸩) := by
    simp only [shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_laurent_subalgebra_smul]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul]
  simp only [hχ, hf, smul_eq_mul]

private lemma prod_pairwise_sub_ne_zero {n : ℕ} (x : Fin n → ℂ) : Function.Injective x ↔
    ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (x q.1 - x q.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
  exact ⟨fun h a b hab => h.ne hab, fun h a b hab => by_contra fun eva_108 => h a b eva_108 hab⟩

private lemma exists_shift_injective_values (e : ArithmeticProductHypotheses) (sp : torus_action_condition) {g n k : ℕ} {M : CyclicInvariantDivisor ℂ g n} (hM : M.theta_value_entry_nonvanishing)
    (hinj : Function.Injective M.val) (hg : 2 * g + 2 ≤ k) : ∃ a' : Fin (k + 1) → ℤ,
      Function.Injective fun i => value_1 (M.val i) (shift M.toFixedPairDecomposition (k + 1) fun j => (a' j : ℂ)) := by
  let L : Fin n → Fin n → MvPolynomial (Fin (k + 1)) ℂ := fun i j =>
    MvPolynomial.C (M.val i (k + 1) - M.val j (k + 1)) +
      ∑ l : Fin (k + 1), MvPolynomial.C (M.val i l - M.val j l) * MvPolynomial.X l
  have hL : ∀ x i j, MvPolynomial.eval x (L i j) =
      (M.val i (k + 1) - M.val j (k + 1)) + ∑ l : Fin (k + 1), (M.val i l - M.val j l) * x l := by
    intro x i j
    simp [L]
  have com_102 : ∀ (x : Fin (k + 1) → ℂ) i,
      value_1 (M.val i) (shift M.toFixedPairDecomposition (k + 1) x) = M.val i (k + 1) + ∑ l, x l * M.val i l :=
    fun x i => value_shift e.points hM.1 (hM.2 i) x
  have eva_108 : ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), L q.1 q.2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    rintro ⟨i, j⟩ hq house_zero_2
    have hij : i ≠ j := (Finset.mem_filter.1 hq).2
    have h0 : M.val i (k + 1) - M.val j (k + 1) = 0 := by
      have := hL 0 i j
      simp only [house_zero_2, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hl : ∀ l : Fin (k + 1), M.val i l = M.val j l := by
      intro l
      have := hL (Pi.single l 1) i j
      simp only [house_zero_2, map_zero, h0, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.1 this.symm)
    have hp := (e.points ℂ g M.toFixedPairDecomposition hM.1).2
    obtain ⟨χ, hχ⟩ := (hp _ (hM.2 i)).1
    obtain ⟨χ', hχ'⟩ := (hp _ (hM.2 j)).1
    have hf := (hp _ (hM.2 i)).2.1
    have hf' := (hp _ (hM.2 j)).2.1
    have h_loc_22698 : χ = χ' := (sp g k M.toFixedPairDecomposition hM.1 hg).1 χ χ' fun l y hy => by
      rw [hχ, hχ', hy, hf, hf']
      exact hl ⟨l, by omega⟩
    refine hij (hinj (funext fun l => ?_))
    have hmem : M.f l ∈ M.ring := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [← hf, ← hf']
    exact (hχ ⟨_, hmem⟩).symm.trans ((congrArg (fun χ₀ => χ₀ ⟨_, hmem⟩) h_loc_22698).trans (hχ' ⟨_, hmem⟩))
  obtain ⟨a', ha'⟩ := ArithmeticProducts.exists_integer_eval_ne_zero eva_108
  refine ⟨a', (prod_pairwise_sub_ne_zero _).2 ?_⟩
  rw [MvPolynomial.eval_prod] at ha'
  convert ha' using 2 with q
  rw [hL, com_102, com_102, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

theorem differential_field_condition_holds : derivation_compatibility_condition := by
  intro e exists_common_period_mod_ideal transfer_definable_iff_from_distinguished_model sp g_of_lefschetz_and_symmetric_operators g n k d R _ _ _ _ M hM hS hinj hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i (ρ : R →+* ℂ), DifferentialGenericPoint (M.toFixedPairDecomposition.map ρ) (ρ ∘ M.val i) ∧
      ∀ y, value_1 (ρ ∘ M.val i) (y.map ρ) = ρ (value_1 (M.val i) y) :=
    fun i ρ => ((e.points R g M.toFixedPairDecomposition hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ ρ
  have hV : ∀ ρ : R →+* ℂ, (M.map ρ).theta_value_entry_nonvanishing :=
    fun ρ => ⟨((e.bounded_height_interpolation g R M.toFixedPairDecomposition hM.1).2.2.2.2 ℂ ρ).1, fun i => (exists_ad_nilpotent_eigenvector_of_row_pairings i ρ).1⟩
  have h_loc_20222 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ),
      shift (M.map ρ).toFixedPairDecomposition m (fun j => (b j : ℂ)) = (shift M.toFixedPairDecomposition m fun j => (b j : R)).map ρ := by
    intro ρ m b
    show shift (M.toFixedPairDecomposition.map ρ) m _ = _
    rw [← ArithmeticProducts.shift_map]
    simp only [map_intCast]
  have h_loc_302 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ) i,
      value_1 ((M.map ρ).val i) (shift (M.map ρ).toFixedPairDecomposition m (fun j => (b j : ℂ))) =
        ρ (value_1 (M.val i) (shift M.toFixedPairDecomposition m fun j => (b j : R))) := by
    intro ρ m b i
    rw [h_loc_20222]
    exact (exists_ad_nilpotent_eigenvector_of_row_pairings i ρ).2 _
  obtain ⟨ι, hι⟩ := ArithmeticProducts.exists_complex_embedding_of_countable_domain R
  have h_inj_11 : Function.Injective (M.map ι).val := fun i j h => hinj (funext fun l => hι (congrFun h l))
  obtain ⟨a', ha'⟩ := exists_shift_injective_values (k := k) e sp (hV ι) h_inj_11 (by omega)
  obtain ⟨Q, h_ne_zero_368, hQ⟩ := g_of_lefschetz_and_symmetric_operators g n k d (M.map ι) (fun j => (a' j : ℂ)) (hV ι) hg hd
  obtain ⟨a, ha⟩ := ArithmeticProducts.exists_integer_eval_ne_zero h_ne_zero_368
  have h_loc_3054 : ∀ ρ : R →+* ℂ, ∃ w : analytic_family_type k d n,
      analytic_family_extension_condition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) w ∧
      (∀ v, analytic_family_extension_condition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) v → v = w) ∧
      ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 := by
    intro ρ
    obtain ⟨w, h_arg_4713, h_arg_12500, hw₁, hw₂, hw₃, hw⟩ := transfer_definable_iff_from_distinguished_model g n k d Unit ⊤ (M.map ρ).card_mul_error_le (fun _ => M.map ρ) (fun _ j => (a j : ℂ))
      (fun _ j => (a' j : ℂ)) hk hg' hd (fun _ => ⟨hV ρ, rfl⟩) (fun _ => Algebra.mem_top)
      (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top)
    exact ⟨w (), ((hw ()).1 _).2 rfl, fun v wed_100 => ((hw ()).1 v).1 wed_100, fun i => ((hw ()).2.2 i).1⟩
  obtain ⟨c, hc, H⟩ := e.differential_field_condition_7 g k d hk hd
  obtain ⟨φ, hφ, h_measurable_34⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le hM.1 hg' fun j => (a j : R)
  obtain ⟨f, hf, hfm⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le hM.1 (hg'.trans k.le_succ) fun j => (a' j : R)
  obtain ⟨assemble_modular_levels, D, hD⟩ := H R M.toFixedPairDecomposition φ.1 f.1 hM.1 φ.2 f.2 h_measurable_34 hfm
  obtain ⟨hsep, h_arg_3769⟩ := ArithmeticProducts.exists_separability_test D d
  obtain ⟨Θ, hΘ⟩ := exists_common_period_mod_ideal k hk
  obtain ⟨T, hT⟩ : ∃ T : Fin n → R, T = fun i => value_1 (M.val i) (shift M.toFixedPairDecomposition k fun j => (a j : R)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → R, Y = fun i => value_1 (M.val i) (shift M.toFixedPairDecomposition (k + 1) fun j => (a' j : R)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : R, h = hsep * (∏ i, MvPolynomial.aeval (fun o : Option (PairedCoordinateIndices k) => o.elim (T i) assemble_modular_levels) Θ) *
      (∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (T q.1 - T q.2)) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (Y q.1 - Y q.2) := ⟨_, rfl⟩
  have key : ∀ (ρ : R →+* ℂ) (u : analytic_family_type k d n), analytic_family_extension_condition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) u →
      (ρ h ≠ 0 ↔ (monic_of_monic_specializations u.1.2).Separable ∧ (∀ i, (u.1.F (u.2 i).1).Separable) ∧
        Function.Injective (fun i => (u.2 i).1) ∧ Function.Injective (fun i => (u.2 i).2)) := by
    intro ρ u hu
    have hfst : (fun i => (u.2 i).1) = fun i => ρ (T i) := funext fun i => by
      rw [hu.2 i, hT]
      exact h_loc_302 ρ k a i
    have hsnd : (fun i => (u.2 i).2) = fun i => ρ (Y i) := funext fun i => by
      rw [hu.2 i, hY]
      exact h_loc_302 ρ (k + 1) a' i
    obtain ⟨φ', hφ', h_arg_2463⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le (hV ρ).1 hg' fun j => (a j : ℂ)
    obtain ⟨f', hf', h_monic_42⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
    have mat_106 := hu.1 φ' f' hφ' hf'
    obtain ⟨v, wed_100, h_loc_20351, h_loc_22464⟩ := hD ρ φ' f' (by rw [hφ', h_loc_20222, hφ]) (by rw [hf', h_loc_20222, hf])
    have hA := e.field_differential_condition.1 g _ (hV ρ).1
    have h1 : u.1.1 = ρ ∘ assemble_modular_levels :=
      ((e.finite_coordinate_condition_8 _ g k φ' f' hA hk h_arg_2463 h_monic_42).2.1.unique mat_106.2.2.1 wed_100.2.2.1).trans h_loc_20351
    have h2 : monic_of_monic_specializations u.1.2 = monic_of_monic_specializations v.2 := (e.differential_condition_2 _ g k φ' f' hA hk h_arg_2463 h_monic_42).1.unique
      ⟨specialization_monic _, mat_106.2.2.2⟩ ⟨specialization_monic _, wed_100.2.2.2⟩
    have hs : (monic_of_monic_specializations u.1.2).Separable ↔ ρ hsep ≠ 0 := by
      rw [h2]
      exact h_arg_3769 ρ c _ (Int.cast_ne_zero.2 hc) (specialization_monic _) (nat_degree_monic_specialization _) h_loc_22464
    have hθ : (∀ i, (u.1.F (u.2 i).1).Separable) ↔
        ∏ i, ρ (MvPolynomial.aeval (fun o : Option (PairedCoordinateIndices k) => o.elim (T i) assemble_modular_levels) Θ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      refine forall_congr' fun i => ?_
      have h_loc_341 : ρ (MvPolynomial.aeval (fun o : Option (PairedCoordinateIndices k) => o.elim (T i) assemble_modular_levels) Θ) =
          MvPolynomial.aeval (fun o : Option (PairedCoordinateIndices k) => o.elim (ρ (T i)) (ρ ∘ assemble_modular_levels)) Θ := by
        refine (MvPolynomial.comp_aeval_apply _ ρ.toIntAlgHom Θ).trans (congrArg (MvPolynomial.aeval · Θ) ?_)
        funext o
        cases o <;> rfl
      rw [← hΘ d u.1 (u.2 i).1, congrFun hfst i, h1, h_loc_341]
      simp
    rw [hfst, hsnd, prod_pairwise_sub_ne_zero, prod_pairwise_sub_ne_zero, hs, hθ, hh]
    simp only [map_mul, map_prod, map_sub, mul_ne_zero_iff, and_assoc]
  have h_loc_22390 : ι h ≠ 0 := by
    obtain ⟨w, hw, -, -⟩ := h_loc_3054 ι
    have hlo_168 := (hQ (fun j => (a j : ℂ)) w ha hw).2.2 ⟨hS ℂ ι hι, h_inj_11⟩
    have hY' : (fun i => (w.2 i).2) = fun i =>
        value_1 ((M.map ι).val i) (shift (M.map ι).toFixedPairDecomposition (k + 1) fun j => (a' j : ℂ)) :=
      funext fun i => by rw [hw.2 i]
    exact (key ι w hw).2 ⟨hlo_168.1.2, fun i => (hlo_168.2.1 i).2.1, hlo_168.2.2, hY' ▸ ha'⟩
  refine ⟨a, a', h, fun h0 => h_loc_22390 (by rw [h0, map_zero]), fun ρ u hρ hu => ?_⟩
  obtain ⟨hs, hF, h1, h2⟩ := (key ρ u hu).1 hρ
  obtain ⟨w, -, hwu, scaled_root_bound⟩ := h_loc_3054 ρ
  obtain rfl := hwu u hu
  obtain ⟨φ', hφ', h_arg_2463⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le (hV ρ).1 hg' fun j => (a j : ℂ)
  obtain ⟨f', hf', -⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
  have mat_106 := hu.1 φ' f' hφ' hf'
  have hA := e.field_differential_condition.1 g _ (hV ρ).1
  exact ⟨⟨(e.intermediate_field_differential_condition_2 _ g k d φ' f' u.1 hA hk mat_106).2.1 hs, fun i => ⟨mem_univ _, hF i, scaled_root_bound i⟩, h1⟩, h2⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
