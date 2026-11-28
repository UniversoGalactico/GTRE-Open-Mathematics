import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from verifiers.cli import load_case,check_case

class CLITests(TestCase):
    def test_example(self):
        path=Path(__file__).resolve().parents[1]/'docs/learn/path4.json';data=load_case(path)
        self.assertTrue(check_case(data)['valid']);self.assertTrue(check_case(data,True)['valid'])
        data['labels']=[0,1,2,3];self.assertEqual(check_case(data)['defect'],2)
    def test_bad_input(self):
        with TemporaryDirectory() as tmp:
            p=Path(tmp)/'case.json'
            bad=['{"order":2,"order":2,"edges":[[0,1]]}', '{"order":2,"edges":[[0,1]],"root":false}', '{"order":3,"edges":[[0,1],[0,1]]}', '{"order":1,"edges":[],"labels":[NaN]}', '{"order":1,"edges":[],"labels":[true]}']
            for text in bad:
                p.write_text(text)
                with self.assertRaises(ValueError):load_case(p)
    def test_consistent_not_graceful(self):
        data={'order':2,'edges':[[0,1]],'labels':[0,10],'root':0}
        self.assertTrue(check_case(data,True)['valid']);self.assertFalse(check_case(data)['valid'])
