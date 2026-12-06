"""Exercise security-relevant scanner behavior; not Lean proof tests."""
import importlib.util,tempfile,unittest
from pathlib import Path
spec=importlib.util.spec_from_file_location('audit',Path(__file__).parents[1]/'scripts/audit.py')
audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)
class ScannerTests(unittest.TestCase):
    def scan(self,files):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            for name,content in files.items():
                p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(content)
            return audit.source_audit(root)
    def test_forbidden_constructs(self):
        _,_,bad,_=self.scan({'Nested/Attack.lean':'''set_option debug.skipKernelTC true
unsafe def f := 0
@[implemented_by f] def g := 0
@[extern "f"] def h := 0
'''})
        for name in ['debug.skipKernelTC','unsafe','implemented_by','extern']:
            self.assertTrue(any(name in b for b in bad),name)
    def test_nested_comments_and_strings(self):
        _,counts,bad,inv=self.scan({'Safe.lean':'''/- unsafe /- axiom -/ extern -/
-- set_option debug.skipKernelTC true
#check "sorry unsafe instance macro notation"
theorem unfinished : True := by
  sorry
'''})
        self.assertEqual(counts,{'Safe.lean':1});self.assertEqual(bad,[]);self.assertEqual(inv,[])
    def test_declaration_inventory(self):
        src='''local instance : Inhabited Nat := ⟨0⟩
scoped notation "X" => Nat
macro "x" : term => `(0)
elab "y" : term => pure (mkNatLit 0)
syntax "z" : term
macro_rules | `(z) => `(0)
elab_rules : term | `(z) => pure (mkNatLit 0)
'''
        _,_,bad,inv=self.scan({'Defs.lean':src})
        self.assertEqual(bad,[])
        self.assertEqual([d['kind'] for d in inv],list(audit.INVENTORY[:0])+['instance','notation','macro','elab','syntax','macro_rules','elab_rules'])
        self.assertEqual(inv[1]['line'],2);self.assertIn('"X"',inv[1]['source'])
    def test_dependency_cache_excluded(self):
        files,_,bad,_=self.scan({'.lake/packages/x/Unsafe.lean':'unsafe def f := 0','Audit.lean':'#check Nat'})
        self.assertEqual(len(files),1);self.assertEqual(bad,[])
    def test_axiom_output_parser(self):
        log="'a' depends on axioms: [propext,\n sorryAx]\n'b' does not depend on any axioms\n"
        self.assertEqual(audit.parse_axioms(log),{'a':['propext','sorryAx'],'b':[]})
if __name__=='__main__':unittest.main()
