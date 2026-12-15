import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.FactorialMemPrimeOfLogNormBound_M12583
import P.Value_M43720
set_option autoImplicit false

open CategoryTheory NumberField Module Additive in
theorem CanonicalHeights_1.P.height_bound_of_cm_count (wd : AbelianSetting_1.CMFieldProperties_1) (matrix_reduction_of_auxiliary_bounds : ∃ B, AbelianSetting_1.Count_1 B) : CanonicalHeights_1.uniform_card_bound_of_log_height_le := by
  intro K _ g H
  obtain ⟨B, c⟩ := matrix_reduction_of_auxiliary_bounds
  obtain ⟨l, -, hl⟩ := c (g + _) (_ + _ + ⌈Real.exp H⌉₊) K (le_min (Nat.le_add_left _ g) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨l.map fun A : AbelianSetting_1.AbelianVariety_1 K => w_arith.AbelianHeights_1.AbelianVariety_1.mk A.toGrp.X A.toGrp.grp A.proper A.integral, fun A d ⟨_, ⟨S, s1, s2⟩, _⟩ => ?_⟩
  obtain ⟨A', m, ⟨e⟩⟩ := hl ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨d.le.trans (Nat.le_add_right _ _), fun w u => (((wd.1 K).2 _).2.1 w).2 (by
    intro p _ e s n P h1 h2 h3 h4
    exact congrArg (fun Q : A.abelian_variety_data => (toMul Q).left) (s1 w (fun a => u (DedekindCategory.factorial_mem_prime_of_log_norm_bound s2 (Nat.le_add_left _ _) a)) 
      (AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun q => by rw [eq_ratCast (algebraMap ℚ _) q, map_ratCast]) (fun x => s.commutes x)
      ⟨p, inferInstance, e, h1, h2⟩ n (ofMul P) h3 h4))⟩
  exact ⟨_, List.mem_map_of_mem m, DedekindCategory.symplectic_similitude_product_transport e⟩
